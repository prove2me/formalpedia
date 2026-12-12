-- Prove2me | solution 1 for ExPostPrivacy.above_threshold
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:36:38.436147+00:00
-- url     : https://prove2.me/submissions/5894a8ab-7716-4f37-8979-59a07c57f531
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2f.hex_b8.Thm_ExPostPrivacy_selected_prefix_density
import Theorems.hex_46.hex_fd.Thm_ExPostPrivacy_laplace_test_mass
import Definitions.hex_83.hex_ed.Def_ExPostPrivacy_Test

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

open ExPostPrivacy


theorem solution {X Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (adj : X → X → Prop) (M : X → Measure (ℕ → Y)) (e : ℕ → ℝ) (β : ℝ)
    (hp : PrefixBound adj M e β) (k : ℕ) (τ D : ℝ) (hD : 0 < D)
    (u : Y → X → ℝ) (hu : ∀ x, Measurable (fun y => u y x))
    (hs : ∀ y x x', adj x x' → |u y x - u y x'| ≤ D)
    (g : Schedule) (ν : Measure (Trace 1)) (hn : LaplacePath g ν) :
    Certified adj (testLaw k M u τ g ν) (fun y => e y.1 + 2*D / g.t y.1) β := by
  let Z := Trace 1 × (Fin (k+1) → ℝ)
  let R := ℕ × Bool × (ℕ → Y)
  let P := ν.prod (Measure.pi fun i : Fin (k+1) => PrivLearn.Generic.laplace (2 * g.t i.val))
  let mark := fun x p => ((tested k u τ x p).1, (tested k u τ x p).2.1)
  let emit := fun (i : ℕ × Bool) (w : ℕ → Y) => (i.1,i.2,w)
  let tag := fun y : R => (y.1,y.2.1)
  let read := fun y : R => y.2.2
  let A := fun x i => {p | mark x p = i}
  let L := testLaw k M u τ g ν
  obtain ⟨hn',hm,hc,hr⟩ := laplace_test_mass adj k τ D hD u hu hs g ν hn
  have hP : IsProbabilityMeasure P := hn'
  have hM := hp.1
  have hA (x : X) (i : ℕ × Bool) : MeasurableSet (A x i) :=
    hm x (measurableSet_singleton i)
  have hd (x : X) : Pairwise (Function.onFun Disjoint (A x)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj))
  have heq (x : X) (p : (ℕ → Y) × Z) :
      tested k u τ x p = emit (mark x p) (clip (mark x p).1 p.1) := by
    unfold mark tested
    dsimp only
    split <;> rfl
  have ht (x : X) : Measurable (tested k u τ x) := by
    have hcl : Measurable (fun p : ℕ × (ℕ → Y) => clip p.1 p.2) :=
      measurable_from_prod_countable_right fun n =>
        measurable_pi_lambda _ (fun j => measurable_pi_apply (min j n))
    rw [funext (heq x)]
    exact (hm x).fst.prodMk ((hm x).snd.prodMk (hcl.comp ((hm x).fst.prodMk measurable_fst)))
  have hl (x : X) (S : Set R) (hS : MeasurableSet S) :
      L x S = ((M x).prod P) (⋃ i, {p | emit i (clip i.1 p.1) ∈ S} ∩ A x i) := by
    change (((M x).prod P).map (tested k u τ x)) S = _
    rw [Measure.map_apply (ht x) hS]
    congr 1
    ext p
    rw [Set.mem_preimage,heq,Set.mem_iUnion]
    constructor
    · exact fun h => ⟨mark x p,h,rfl⟩
    · rintro ⟨i,h,hi⟩
      change mark x p = i at hi
      rw [hi]
      exact h
  have hlik := selected_prefix_density adj M hp.1 P hP Prod.fst A hA hd hc
    (fun i _ => 2*D/g.t i.1) (fun _ => measurable_const) hr emit
    (fun i => measurable_const.prodMk (measurable_const.prodMk measurable_id))
    tag read (measurable_fst.prodMk measurable_snd.fst) measurable_snd.snd
    (fun _ _ => rfl) (fun _ _ => rfl) L hl
  refine ⟨fun x => Measure.isProbabilityMeasure_map (ht x).aemeasurable,
    (measurable_of_countable (fun n => e n + 2*D/g.t n)).comp measurable_fst,
    fun y => add_nonneg (hp.2.1 _) (div_nonneg (by positivity) (g.pos _).le),hp.2.2.1,?_⟩
  intro x x' hx
  let B := {y : R | fails (prefixLaw M y.1 x) (prefixLaw M y.1 x') (fun _ => e y.1) y.2.2}
  have hB : MeasurableSet B := by
    apply measurableSet_lt
    · exact measurable_from_prod_countable_right fun n =>
        (Measure.measurable_rnDeriv (prefixLaw M n x') (prefixLaw M n x)).comp measurable_snd
    · exact ((measurable_of_countable e).comp measurable_fst).neg.exp.ennreal_ofReal
  refine le_trans (b := L x B) ?_ ?_
  · apply measure_mono_ae
    filter_upwards [hlik.2 x x' hx] with y hy hf
    change (L x').rnDeriv (L x) y < ENNReal.ofReal (Real.exp (-(e y.1 + 2*D/g.t y.1))) at hf
    rw [add_comm,neg_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le] at hf
    exact lt_of_mul_lt_mul_left (hy.trans_lt hf) (by positivity)
  · rw [hl x B hB]
    let C := {w : ℕ → Y | ∃ n, fails (prefixLaw M n x) (prefixLaw M n x') (fun _ => e n) (clip n w)}
    refine le_trans (b := M x C) ?_ (hp.2.2.2 x x' hx)
    have hf : ((M x).prod P).map Prod.fst = M x := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    conv_rhs => rw [← hf]
    refine le_trans ?_ (Measure.le_map_apply measurable_fst.aemeasurable C)
    apply measure_mono
    intro z hz
    obtain ⟨i,hi,_⟩ := Set.mem_iUnion.mp hz
    exact ⟨i.1,hi⟩
