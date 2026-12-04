-- Prove2me | solution 1 for NodeStableProj.Main.lemma_B_1_sorted_program
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:58:57.879889+00:00
-- url     : https://prove2.me/submissions/b180372d-dcdc-4c6e-936e-451adea09024

import Mathlib
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection
import Definitions.hex_d4.hex_54.Def_NodeStableProj_Main_Concurrent
import Definitions.hex_a7.hex_25.Def_NodeStableProj_Main_FastForward
import Definitions.hex_7a.hex_e6.Def_NodeStableProj_Main_Machine

section
open MeasureTheory Set

namespace NodeStableProj.Dev.Lap
open PrivLearn.Generic

lemma lap_Ici (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Ici t) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  unfold laplace
  rw [withDensity_apply _ measurableSet_Ici]
  have e : ∀ x ∈ Ici t, ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) =
      ENNReal.ofReal (Real.exp ((-(1/b)) * x) / (2 * b)) := by
    intro x hx
    rw [abs_of_nonneg (ht.trans hx)]; ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ici e]
  have hneg : -(1/b) < 0 := by rw [neg_lt_zero]; positivity
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_exp_mul_Ioi hneg]
    congr 1
    have : (-(1/b)) * t = -t / b := by ring
    rw [this]
    field_simp
  · exact (integrableOn_exp_mul_Ioi hneg t).div_const _
  · exact Filter.Eventually.of_forall fun x => by positivity

lemma lap_Iic (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Iic (-t)) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  rw [← lap_Ici b t hb ht]
  unfold laplace
  rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Ici]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b))) (Ici t)
  simp only [abs_neg] at this
  rw [← this]
  congr 2
  ext x; simp

lemma lap_prob (b : ℝ) (hb : 0 < b) : IsProbabilityMeasure (laplace b) := by
  constructor
  have h1 : (Iio (0:ℝ)) ∪ Ici 0 = univ := Iio_union_Ici
  rw [← h1, measure_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici]
  have h2 : laplace b (Iio 0) = laplace b (Iic (-0)) := by
    rw [neg_zero]
    have : NullSingletonClass (laplace b) := by unfold laplace; infer_instance
    exact measure_congr Iio_ae_eq_Iic
  rw [h2, lap_Iic b 0 hb le_rfl, lap_Ici b 0 hb le_rfl, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp
  norm_num

end NodeStableProj.Dev.Lap
end

section
open MeasureTheory

namespace NodeStableProj.Dev.L36
open NodeStableProj.Main PrivLearn.Generic NodeStableProj.Dev.Lap

lemma lexPairs_lt (V : Finset ℕ) (p : ℕ × ℕ) (hp : p ∈ lexPairs V) : p.1 < p.2 ∧ p.1 ∈ V ∧ p.2 ∈ V := by
  simp only [lexPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    decide_eq_true_eq] at hp
  obtain ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩ := hp
  exact ⟨huv, hu, hv⟩

lemma lexPairs_nodup (V : Finset ℕ) : (lexPairs V).Nodup := by
  unfold lexPairs
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · apply List.Nodup.map (f := fun v : ℕ => (_, v)) (fun x y h => by simpa using h)
    exact (Finset.sort_nodup _ _).filter _
  · apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
    intro x _ y _ hxy
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro p ⟨v, _, rfl⟩ ⟨w, _, hw⟩
    have := congrArg Prod.fst hw
    simp only at this
    exact hxy this.symm

end NodeStableProj.Dev.L36
end

section
open MeasureTheory

/-! Lazy evaluation of a sequence of operations each reading a fresh coordinate of a product
space. -/

namespace NodeStableProj.Dev.B1law

lemma res1 {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι)
    (g : (∀ i, X i) → ENNReal) (hg : Measurable g) :
    ∫⁻ ω, g ω ∂Measure.pi μ = ∫⁻ ω, ∫⁻ x, g (Function.update ω i x) ∂μ i ∂Measure.pi μ := by
  have mp : MeasurePreserving (fun p : X i × (∀ i, X i) => Function.update p.2 i p.1)
      ((μ i).prod (Measure.pi μ)) (Measure.pi μ) := by
    have hm : Measurable (fun p : X i × (∀ i, X i) => Function.update p.2 i p.1) := by
      refine measurable_pi_iff.2 fun j => ?_
      by_cases h : j = i
      · subst h; simp only [Function.update_self]; exact measurable_fst
      · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have e : (fun p : X i × (∀ i, X i) => Function.update p.2 i p.1) ⁻¹' Set.univ.pi s
        = s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        refine ⟨by simpa using h i, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; simp
        · simpa [Function.update_of_ne hj] using h j
      · intro h j
        by_cases hj : j = i
        · subst hj; simpa using h.1
        · simpa [Function.update_of_ne hj] using h.2 j
    rw [e, Measure.prod_prod, Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => μ j (s j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => μ j (Function.update s i Set.univ j))
        (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  calc ∫⁻ ω, g ω ∂Measure.pi μ
      = ∫⁻ p, g (Function.update p.2 i p.1) ∂((μ i).prod (Measure.pi μ)) :=
        (mp.lintegral_comp hg).symm
    _ = ∫⁻ ω, ∫⁻ x, g (Function.update ω i x) ∂μ i ∂Measure.pi μ :=
        lintegral_prod_symm' _ (hg.comp mp.measurable)

variable {ι κ X β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace X] [MeasurableSpace β]

def upd (ω : ι → κ → X) (i : ι × κ) (x : X) : ι → κ → X :=
  Function.update ω i.1 (Function.update (ω i.1) i.2 x)

lemma measurable_upd (i : ι × κ) :
    Measurable (fun p : (ι → κ → X) × X => upd p.1 i p.2) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  unfold upd
  by_cases h : a = i.1
  · subst h
    simp only [Function.update_self]
    by_cases hb : b = i.2
    · subst hb; simp only [Function.update_self]; exact measurable_snd
    · simp only [Function.update_of_ne hb]
      exact (measurable_pi_apply b).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply b).comp ((measurable_pi_apply _).comp measurable_fst)

variable (μ : κ → Measure X) [∀ j, IsProbabilityMeasure (μ j)]

noncomputable abbrev P : Measure (ι → κ → X) := Measure.pi fun _ : ι => Measure.pi μ

lemma res2 (i : ι × κ) (g : (ι → κ → X) → ENNReal) (hg : Measurable g) :
    ∫⁻ ω, g ω ∂P μ = ∫⁻ ω, ∫⁻ x, g (upd ω i x) ∂μ i.2 ∂P (ι := ι) μ := by
  have hG : Measurable (fun ω : ι → κ → X => ∫⁻ x, g (upd ω i x) ∂μ i.2) :=
    Measurable.lintegral_prod_right' (f := fun p : (ι → κ → X) × X => g (upd p.1 i p.2))
      (hg.comp (measurable_upd i))
  have hupd : Measurable (fun p : (ι → κ → X) × (κ → X) => Function.update p.1 i.1 p.2) := by
    refine measurable_pi_iff.2 fun a => ?_
    by_cases h : a = i.1
    · subst h; simp only [Function.update_self]; exact measurable_snd
    · simp only [Function.update_of_ne h]; exact (measurable_pi_apply a).comp measurable_fst
  unfold P
  rw [res1 (fun _ : ι => Measure.pi μ) i.1 g hg,
    res1 (fun _ : ι => Measure.pi μ) i.1 _ hG]
  refine lintegral_congr fun ω => ?_
  have hg1 : Measurable (fun w : κ → X => g (Function.update ω i.1 w)) :=
    hg.comp (hupd.comp (measurable_const.prodMk measurable_id))
  rw [res1 μ i.2 _ hg1]
  refine lintegral_congr fun w => lintegral_congr fun x => ?_
  simp [upd]

structure Op (ι κ X β : Type*) where
  i : ι × κ
  F : (ι → κ → X) → β → X → β

def run (ops : List (Op ι κ X β)) (b : β) (ω : ι → κ → X) : β :=
  ops.foldl (fun b o => o.F ω b (ω o.i.1 o.i.2)) b

noncomputable def K : List (Op ι κ X β) → ((ι → κ → X) → β → ENNReal) →
    (ι → κ → X) → β → ENNReal
  | [], h, ω, b => h ω b
  | o :: os, h, ω, b => ∫⁻ x, K os h ω (o.F ω b x) ∂μ o.i.2

def Ind {γ : Type*} (i : ι × κ) (g : (ι → κ → X) → γ) : Prop := ∀ ω x, g (upd ω i x) = g ω

def OpMeas (o : Op ι κ X β) : Prop :=
  Measurable (fun p : ((ι → κ → X) × β) × X => o.F p.1.1 p.1.2 p.2)

lemma K_meas (ops : List (Op ι κ X β)) (hm : ∀ o ∈ ops, OpMeas o)
    (h : (ι → κ → X) → β → ENNReal) (hh : Measurable (Function.uncurry h)) :
    Measurable (Function.uncurry (K μ ops h)) := by
  induction ops with
  | nil => exact hh
  | cons o os ih =>
    have ih' := ih (fun o' ho' => hm o' (List.mem_cons_of_mem _ ho'))
    have ho := hm o List.mem_cons_self
    have : Measurable (fun p : ((ι → κ → X) × β) × X =>
        K μ os h p.1.1 (o.F p.1.1 p.1.2 p.2)) :=
      ih'.comp ((measurable_fst.comp measurable_fst).prodMk ho)
    exact Measurable.lintegral_prod_right' (ν := μ o.i.2) this

lemma K_ind (i : ι × κ) (ops : List (Op ι κ X β)) (h : (ι → κ → X) → β → ENNReal)
    (hh : Ind i h) (hF : ∀ o ∈ ops, Ind i o.F) : Ind i (K μ ops h) := by
  induction ops with
  | nil => exact hh
  | cons o os ih =>
    have ih' := ih (fun o' ho' => hF o' (List.mem_cons_of_mem _ ho'))
    intro ω x
    funext b
    show ∫⁻ y, K μ os h (upd ω i x) (o.F (upd ω i x) b y) ∂μ o.i.2
      = ∫⁻ y, K μ os h ω (o.F ω b y) ∂μ o.i.2
    rw [ih' ω x, hF o List.mem_cons_self ω x]

lemma run_meas (ops : List (Op ι κ X β)) (hm : ∀ o ∈ ops, OpMeas o) (A : (ι → κ → X) → β)
    (hA : Measurable A) : Measurable (fun ω => run ops (A ω) ω) := by
  induction ops generalizing A with
  | nil => exact hA
  | cons o os ih =>
    have ho := hm o List.mem_cons_self
    exact ih (fun o' ho' => hm o' (List.mem_cons_of_mem _ ho'))
      (fun ω => o.F ω (A ω) (ω o.i.1 o.i.2))
      (ho.comp ((measurable_id.prodMk hA).prodMk
        ((measurable_pi_apply _).comp (measurable_pi_apply _))))

lemma upd_ne (ω : ι → κ → X) (i j : ι × κ) (h : j ≠ i) (x : X) :
    upd ω i x j.1 j.2 = ω j.1 j.2 := by
  unfold upd
  by_cases h1 : j.1 = i.1
  · have h2 : j.2 ≠ i.2 := fun h2 => h (Prod.ext h1 h2)
    rw [h1, Function.update_self, Function.update_of_ne h2]
  · rw [Function.update_of_ne h1]

lemma lazy (ops : List (Op ι κ X β)) (hm : ∀ o ∈ ops, OpMeas o)
    (h : (ι → κ → X) → β → ENNReal) (hh : Measurable (Function.uncurry h))
    (A : (ι → κ → X) → β) (hA : Measurable A)
    (nd : (ops.map Op.i).Nodup)
    (hF : ∀ o ∈ ops, ∀ o' ∈ ops, Ind o.i o'.F)
    (hhI : ∀ o ∈ ops, Ind o.i h)
    (hAI : ∀ o ∈ ops, Ind o.i A) :
    ∫⁻ ω, h ω (run ops (A ω) ω) ∂P μ = ∫⁻ ω, K μ ops h ω (A ω) ∂P (ι := ι) μ := by
  induction ops generalizing A with
  | nil => rfl
  | cons o os ih =>
    have ho := hm o List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at nd
    have hm' : ∀ o' ∈ os, OpMeas o' := fun o' ho' => hm o' (List.mem_cons_of_mem _ ho')
    let A' : (ι → κ → X) → β := fun ω => o.F ω (A ω) (ω o.i.1 o.i.2)
    have hA' : Measurable A' := ho.comp ((measurable_id.prodMk hA).prodMk
      ((measurable_pi_apply _).comp (measurable_pi_apply _)))
    have hA'I : ∀ o' ∈ os, Ind o'.i A' := by
      intro o' ho' ω x
      have hne : o.i ≠ o'.i := fun e => nd.1 (e ▸ List.mem_map_of_mem ho')
      show o.F (upd ω o'.i x) (A (upd ω o'.i x)) (upd ω o'.i x o.i.1 o.i.2) = _
      rw [hF o' (List.mem_cons_of_mem _ ho') o List.mem_cons_self ω x,
        hAI o' (List.mem_cons_of_mem _ ho') ω x, upd_ne ω o'.i o.i hne]
    have e1 := ih hm' A' hA' nd.2
      (fun a ha b hb => hF a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha => hhI a (List.mem_cons_of_mem _ ha)) hA'I
    refine e1.trans ?_
    have hKm := K_meas μ os hm' h hh
    have hg : Measurable (fun ω => K μ os h ω (A' ω)) := hKm.comp (measurable_id.prodMk hA')
    rw [res2 μ o.i _ hg]
    refine lintegral_congr fun ω => lintegral_congr fun x => ?_
    have hK : Ind o.i (K μ os h) := K_ind μ o.i os h (hhI o List.mem_cons_self)
      (fun o' ho' => hF o List.mem_cons_self o' (List.mem_cons_of_mem _ ho'))
    show K μ os h (upd ω o.i x) (o.F (upd ω o.i x) (A (upd ω o.i x))
      (upd ω o.i x o.i.1 o.i.2)) = K μ os h ω (o.F ω (A ω) x)
    have e2 : upd ω o.i x o.i.1 o.i.2 = x := by simp [upd]
    rw [hK ω x, hF o List.mem_cons_self o List.mem_cons_self ω x,
      hAI o List.mem_cons_self ω x, e2]

end NodeStableProj.Dev.B1law
end

section
/-! The program, and the abstract (tape-driven) algorithm that it computes. -/

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main

/-! ### The abstract algorithm -/

structure AS where
  e : ℕ → ℝ
  c : ℕ → ℕ
  f : ℕ → Bool
  s : ℕ → ℕ
  H : List (ℕ × ℕ)
  a : Bool
  bad : Bool

def AS.init : AS := ⟨fun _ => 0, fun _ => 0, fun _ => false, fun _ => 0, [], false, false⟩

noncomputable def p0val (τ ε η : ℝ) (c : ℕ) : ℝ :=
  if 0 ≤ τ + η - c then Real.exp (-((τ + η - c) * (ε / 4))) / 2
  else 1 - Real.exp ((τ + η - c) * (ε / 4)) / 2

noncomputable def qval (p : ℝ) (L : ℕ) : ℝ := 1 - Real.exp ((L : ℝ) * Real.log (1 - p))

def br (D Dh u a : ℕ) (b : Bool) (σ : AS) : AS :=
  if σ.f u then σ else
    { σ with
      c := Function.update σ.c u (σ.c u + a)
      f := Function.update σ.f u b
      bad := σ.bad || (b && decide (σ.c u + a < D)) || (!b && decide (Dh ≤ σ.c u + a)) }

noncomputable def gstep (D Dh : ℕ) (τ ε : ℝ) (u a L s' : ℕ) (x : ℝ) (σ : AS) : AS :=
  br D Dh u a (decide (x ≤ qval (p0val τ ε (σ.e u) (σ.c u + a)) L))
    { σ with s := Function.update σ.s u s' }

def pre (u v : ℕ) (σ : AS) : AS :=
  { σ with a := !σ.f u && !σ.f v
           H := if (!σ.f u && !σ.f v) then σ.H ++ [(u, v)] else σ.H }

def aval (σ : AS) : ℕ := if σ.a then 1 else 0

inductive AOp
  | eta (u : ℕ)
  | skip (u r : ℕ)
  | procA (u v : ℕ)
  | procB (v : ℕ)

def AOp.vtx : AOp → ℕ
  | .eta u => u
  | .skip u _ => u
  | .procA u _ => u
  | .procB v => v

def setEta (u : ℕ) (η : ℝ) (σ : AS) : AS :=
  { σ with e := Function.update σ.e u η, s := Function.update σ.s u 1 }

noncomputable def tstep (D Dh : ℕ) (τ ε : ℝ) : AOp → ℝ → AS → AS
  | .eta u, x, σ => setEta u (lapInv (2 / ε) x) σ
  | .skip u r, x, σ => gstep D Dh τ ε u 0 (r - σ.s u) r x σ
  | .procA u v, x, σ => gstep D Dh τ ε u (aval (pre u v σ)) 1 (σ.s u + 1) x (pre u v σ)
  | .procB v, x, σ => gstep D Dh τ ε v (aval σ) 1 (σ.s v + 1) x σ

noncomputable def trun (D Dh : ℕ) (τ ε : ℝ) (t : ℕ → unitInterval) :
    List AOp → ℕ → AS → AS
  | [], _, σ => σ
  | o :: os, i, σ => trun D Dh τ ε t os (i + 1) (tstep D Dh τ ε o (t i) σ)

def edgeOps (p : ℕ × ℕ) : List AOp :=
  [.skip p.1 (p.2 - 1), .skip p.2 p.1, .procA p.1 p.2, .procB p.2]

def aops (n : ℕ) (l : List (ℕ × ℕ)) : List AOp :=
  (List.range' 1 n).map AOp.eta ++ (l.flatMap edgeOps ++
    (List.range' 1 n).map fun u => AOp.skip u n)

/-! ### The greedy fallback -/

def gstepG (Dh : ℕ) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (p : ℕ × ℕ) : (ℕ → ℕ) × List (ℕ × ℕ) :=
  if g.1 p.1 < Dh ∧ g.1 p.2 < Dh then
    (Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2 (g.1 p.2 + 1), g.2 ++ [p])
  else g

def greedy (Dh : ℕ) (l : List (ℕ × ℕ)) : (ℕ → ℕ) × List (ℕ × ℕ) :=
  l.foldl (gstepG Dh) (fun _ => 0, [])

def toE (l : List (ℕ × ℕ)) : Finset (Sym2 ℕ) := (l.map fun p => s(p.1, p.2)).toFinset

def outE (Dh : ℕ) (l : List (ℕ × ℕ)) (σ : AS) : Finset (Sym2 ℕ) :=
  if σ.bad then toE (greedy Dh l).2 else toE σ.H

/-! ### The program

Pointers: 0 zero, 1 output base, 2 D, 3 D̂, 4 n, 5 m, 6/7/9/8 the constants 1/2/3/4,
10 vertex, 11 increment, 12 length, 13 new `s`, 14 bad, 15 add, 16-21 temporaries, 22 vertex loop,
23 edge pointer, 24 `u`, 25 `v`, 26 next output cell, 27 output count, 28 temporary, 29 `n+1`.
Reals: 0 zero, 1 ε, 2 one, 3 half, 4 τ, 5 ε/4, 6 2/ε, 7 draw.
Integer cells of vertex `u`: count `-4u`, flag `1-4u`, `s` `2-4u`, greedy degree `3-4u`;
real cell `u` holds `η_u`. -/

abbrev c_ (x : SmaleNinth.RAMInstr) : Instr := Instr.core x

noncomputable def gblock (pc : ℕ) : List Instr :=
  [ .pmul 21 8 10, .psub 16 0 21, .padd 17 16 6, .padd 18 16 7, .istore 18 13,
    .draw 7, .iload 19 16, .padd 19 19 11, .toReal 8 19, c_ (.load 9 10),
    c_ (.add 10 4 9), c_ (.sub 10 10 8), c_ (.mul 11 10 5), c_ (.sub 12 0 10),
    c_ (.jle 12 (pc + 19)),
    .exp 11 11, c_ (.mul 11 11 3), c_ (.sub 13 2 11), c_ (.pjle 0 0 (pc + 22)),
    c_ (.sub 11 0 11), .exp 11 11, c_ (.mul 13 11 3),
    c_ (.sub 11 2 13), .log 11 11, .toReal 14 12, c_ (.mul 11 14 11), .exp 11 11,
    c_ (.sub 15 2 11), .iload 20 17, c_ (.pjle 6 20 (pc + 39)),
    .istore 16 19, c_ (.sub 16 7 15), c_ (.jle 16 (pc + 36)),
    .istore 17 0, c_ (.pjle 3 19 (pc + 38)), c_ (.pjle 0 0 (pc + 39)),
    .istore 17 6, c_ (.pjle 2 19 (pc + 39)),
    c_ (.pset 14 1) ]

noncomputable def skipB (pc : ℕ) : List Instr :=
  [ .pmul 21 8 10, .psub 18 0 21, .padd 18 18 7, .iload 28 18, c_ (.pset 12 0),
    c_ (.pset 11 0), c_ (.pjle 13 28 (pc + 8)), .psub 12 13 28 ] ++ gblock (pc + 8)

noncomputable def procBk (pc : ℕ) : List Instr :=
  [ .pmul 21 8 10, .psub 18 0 21, .padd 18 18 7, .iload 13 18, c_ (.pinc 13),
    c_ (.pset 12 1), c_ (.pcopy 11 15) ] ++ gblock (pc + 7)

noncomputable def etaB (pc : ℕ) : List Instr :=
  [ .draw 7, c_ (.sub 16 3 7), c_ (.jle 16 (pc + 7)),
    c_ (.add 17 7 7), .log 17 17, c_ (.mul 11 6 17), c_ (.pjle 0 0 (pc + 12)),
    c_ (.sub 17 2 7), c_ (.add 17 17 17), .log 17 17, c_ (.mul 11 6 17), c_ (.sub 11 0 11),
    c_ (.store 22 11), .pmul 21 8 22, .psub 18 0 21, .padd 18 18 7, .istore 18 6 ]

noncomputable def etaLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 29 22 (pc + 20))] ++ (etaB (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)])

def addBk (pc : ℕ) : List Instr :=
  [ .pmul 21 8 24, .psub 16 0 21, .padd 17 16 6, .iload 20 17,
    .pmul 21 8 25, .psub 16 0 21, .padd 17 16 6, .iload 19 17,
    c_ (.pset 15 0), c_ (.pjle 6 20 (pc + 18)), c_ (.pjle 6 19 (pc + 18)),
    c_ (.pset 15 1), .istore 26 24, .padd 28 26 6, .istore 28 25, .padd 26 26 7,
    c_ (.pinc 27), .istore 1 27 ]

noncomputable def edgeBody (pc : ℕ) : List Instr :=
  [ .iload 24 23, .padd 28 23 6, .iload 25 28, c_ (.pcopy 10 24), .psub 13 25 6 ] ++
  (skipB (pc + 5) ++ ([ c_ (.pcopy 10 25), c_ (.pcopy 13 24) ] ++
  (skipB (pc + 54) ++ (addBk (pc + 101) ++ ([ c_ (.pcopy 10 24) ] ++
  (procBk (pc + 120) ++ ([ c_ (.pcopy 10 25) ] ++ procBk (pc + 167))))))))

noncomputable def edgeLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 1 23 (pc + 216))] ++ (edgeBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)])

noncomputable def finBody (pc : ℕ) : List Instr :=
  [ c_ (.pcopy 10 22), c_ (.pcopy 13 4) ] ++ skipB (pc + 2)

noncomputable def finLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 29 22 (pc + 52))] ++ (finBody (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)])

def greedyBody (pc : ℕ) : List Instr :=
  [ .iload 24 23, .padd 28 23 6, .iload 25 28,
    .pmul 21 8 24, .psub 16 9 21, .iload 20 16,
    .pmul 21 8 25, .psub 17 9 21, .iload 19 17,
    c_ (.pjle 3 20 (pc + 21)), c_ (.pjle 3 19 (pc + 21)),
    .istore 26 24, .padd 28 26 6, .istore 28 25, .padd 26 26 7, c_ (.pinc 27), .istore 1 27,
    c_ (.pinc 20), .istore 16 20, c_ (.pinc 19), .istore 17 19 ]

def greedyLoop (pc : ℕ) : List Instr :=
  [c_ (.pjle 1 23 (pc + 24))] ++ (greedyBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)])

noncomputable def prologue : List Instr :=
  [ c_ (.pset 6 1), c_ (.pset 7 2), c_ (.pset 9 3), c_ (.pset 8 4),
    .iload 2 0, .iload 3 6, .iload 4 7, .iload 5 9,
    c_ (.load 1 0), c_ (.const 2 1), c_ (.const 3 (1 / 2)),
    .padd 28 2 3, .toReal 4 28, c_ (.mul 4 4 3), c_ (.const 17 4), c_ (.div 5 1 17),
    c_ (.const 17 2), c_ (.div 6 17 1),
    .padd 1 8 4, .padd 1 1 5, .padd 1 1 5, .padd 26 1 6, .padd 29 4 6, c_ (.pset 22 1) ]

noncomputable def prog : Program :=
  prologue ++ (etaLoop 24 ++ ([.padd 23 8 4] ++ (edgeLoop 45 ++ ([c_ (.pset 22 1)] ++
  (finLoop 262 ++ ([ c_ (.pjle 14 0 343), c_ (.pset 27 0), .istore 1 27, .padd 26 1 6,
    .padd 23 8 4 ] ++ (greedyLoop 319 ++ [.halt])))))))

end NodeStableProj.Dev.Prog
end

section
/-! A Hoare-style kit for the machine: `To P t k s Q` says that from `s` a state satisfying `Q`
is reached within `k` steps. -/

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main SmaleNinth

abbrev mk (pc : ℕ) (R : ℕ → ℝ) (Pt : ℕ → ℤ) (M : ℤ → ℝ) (I : ℤ → ℤ) (cur : ℕ) : State :=
  ⟨⟨pc, R, Pt, M⟩, I, cur, false⟩

def To (P : Program) (t : ℕ → unitInterval) (k : ℕ) (s : State) (Q : State → Prop) : Prop :=
  ∃ n ≤ k, Q ((step P t)^[n] s)

variable {P : Program} {t : ℕ → unitInterval} {Q Q' : State → Prop} {k : ℕ} {s : State}
  {pc : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ} {M : ℤ → ℝ} {I : ℤ → ℤ} {cur : ℕ}

lemma To.done (h : Q s) : To P t k s Q := ⟨0, Nat.zero_le _, h⟩

lemma To.trans {k1 k2 : ℕ} (h : To P t k1 s Q) (h' : ∀ s', Q s' → To P t k2 s' Q')
    (hk : k1 + k2 ≤ k) : To P t k s Q' := by
  obtain ⟨n, hn, hq⟩ := h
  obtain ⟨m, hm, hq'⟩ := h' _ hq
  refine ⟨m + n, by omega, ?_⟩
  rw [Function.iterate_add_apply]; exact hq'

lemma To.mono {k' : ℕ} (h : To P t k s Q) (hk : k ≤ k') : To P t k' s Q := by
  obtain ⟨n, hn, hq⟩ := h; exact ⟨n, hn.trans hk, hq⟩

lemma To.step1 {s' : State} (hs : step P t s = s') (h : To P t k s' Q) : To P t (k + 1) s Q := by
  obtain ⟨n, hn, hq⟩ := h
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply, hs]; exact hq

def At (P : Program) (pc : ℕ) (code : List Instr) : Prop :=
  ∀ i (h : i < code.length), P[pc + i]? = some code[i]

lemma At.left {a b : List Instr} (h : At P pc (a ++ b)) : At P pc a := by
  intro i hi
  rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]

lemma At.right {a b : List Instr} (h : At P pc (a ++ b)) {pc' : ℕ} (e : pc' = pc + a.length) :
    At P pc' b := by
  intro i hi
  have := h (a.length + i) (by rw [List.length_append]; omega)
  rw [e, Nat.add_assoc, this, List.getElem_append_right (Nat.le_add_right _ _)]
  simp

lemma core_at {i : RAMInstr} (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  simp [coreProgram, h]

section
variable {d a b q i : ℕ} {tg : ℕ}

lemma i_iload (h : P[pc]? = some (.iload d a))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (I (Pt a))) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_istore (h : P[pc]? = some (.istore a b))
    (H : To P t k (mk (pc + 1) R Pt M (Function.update I (Pt a) (Pt b)) cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_padd (h : P[pc]? = some (.padd d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a + Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_psub (h : P[pc]? = some (.psub d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a - Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_pmul (h : P[pc]? = some (.pmul d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a * Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_toReal (h : P[pc]? = some (.toReal d q))
    (H : To P t k (mk (pc + 1) (Function.update R d (Pt q : ℝ)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_exp (h : P[pc]? = some (.exp d a))
    (H : To P t k (mk (pc + 1) (Function.update R d (Real.exp (R a))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_log (h : P[pc]? = some (.log d a))
    (H : To P t k (mk (pc + 1) (Function.update R d (Real.log (R a))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_draw (h : P[pc]? = some (.draw d))
    (H : To P t k (mk (pc + 1) (Function.update R d (t cur)) Pt M I (cur + 1)) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_const {v : ℝ} (h : P[pc]? = some (.core (.const d v)))
    (H : To P t k (mk (pc + 1) (Function.update R d v) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_add (h : P[pc]? = some (.core (.add d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a + R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_sub (h : P[pc]? = some (.core (.sub d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a - R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_mul (h : P[pc]? = some (.core (.mul d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a * R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_div (h : P[pc]? = some (.core (.div d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a / R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_load (h : P[pc]? = some (.core (.load d q)))
    (H : To P t k (mk (pc + 1) (Function.update R d (M (Pt q))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_store (h : P[pc]? = some (.core (.store q i)))
    (H : To P t k (mk (pc + 1) R Pt (Function.update M (Pt q) (R i)) I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pset {c : ℤ} (h : P[pc]? = some (.core (.pset q c)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q c) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pcopy (h : P[pc]? = some (.core (.pcopy q i)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt i)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pinc (h : P[pc]? = some (.core (.pinc q)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt q + 1)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_jle_t (h : P[pc]? = some (.core (.jle i tg))) (hc : R i ≤ 0)
    (H : To P t k (mk tg R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_jle_f (h : P[pc]? = some (.core (.jle i tg))) (hc : ¬ R i ≤ 0)
    (H : To P t k (mk (pc + 1) R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_pjle_t (h : P[pc]? = some (.core (.pjle q i tg))) (hc : Pt q ≤ Pt i)
    (H : To P t k (mk tg R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_pjle_f (h : P[pc]? = some (.core (.pjle q i tg))) (hc : ¬ Pt q ≤ Pt i)
    (H : To P t k (mk (pc + 1) R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

end

end NodeStableProj.Dev.Prog
end

section
/-! Verification of the program: exact simulation of the abstract algorithm. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main SmaleNinth

/-- Fixed data of a run. -/
structure Par where
  n : ℕ
  D : ℕ
  Dh : ℕ
  ε : ℝ
  τ : ℝ
  B : ℤ
  hB : 0 ≤ B
  I0 : ℤ → ℤ

structure Consts (G : Par) (R : ℕ → ℝ) (Pt : ℕ → ℤ) : Prop where
  r0 : R 0 = 0
  r2 : R 2 = 1
  r3 : R 3 = 1 / 2
  r4 : R 4 = G.τ
  r5 : R 5 = G.ε / 4
  r6 : R 6 = 2 / G.ε
  p0 : Pt 0 = 0
  p1 : Pt 1 = G.B
  p2 : Pt 2 = G.D
  p3 : Pt 3 = G.Dh
  p4 : Pt 4 = G.n
  p6 : Pt 6 = 1
  p7 : Pt 7 = 2
  p8 : Pt 8 = 4
  p9 : Pt 9 = 3
  p29 : Pt 29 = (G.n : ℤ) + 1

/-- The registers that hold the constants agree. -/
lemma Consts.congr {G : Par} {R R' : ℕ → ℝ} {Pt Pt' : ℕ → ℤ} (h : Consts G R Pt)
    (hR : ∀ r, r ≤ 6 → R' r = R r) (hP : ∀ r, r ≤ 9 ∨ r = 29 → Pt' r = Pt r) :
    Consts G R' Pt' := by
  constructor
  · rw [hR 0 (by omega)]; exact h.r0
  · rw [hR 2 (by omega)]; exact h.r2
  · rw [hR 3 (by omega)]; exact h.r3
  · rw [hR 4 (by omega)]; exact h.r4
  · rw [hR 5 (by omega)]; exact h.r5
  · rw [hR 6 (by omega)]; exact h.r6
  · rw [hP 0 (by omega)]; exact h.p0
  · rw [hP 1 (by omega)]; exact h.p1
  · rw [hP 2 (by omega)]; exact h.p2
  · rw [hP 3 (by omega)]; exact h.p3
  · rw [hP 4 (by omega)]; exact h.p4
  · rw [hP 6 (by omega)]; exact h.p6
  · rw [hP 7 (by omega)]; exact h.p7
  · rw [hP 8 (by omega)]; exact h.p8
  · rw [hP 9 (by omega)]; exact h.p9
  · rw [hP 29 (by omega)]; exact h.p29

/-- The output list `H` is laid out at the output base, input cells are unchanged. -/
structure OutOK (G : Par) (H : List (ℕ × ℕ)) (Pt : ℕ → ℤ) (I : ℤ → ℤ) : Prop where
  p26 : Pt 26 = G.B + 1 + 2 * H.length
  p27 : Pt 27 = H.length
  len : I G.B = H.length
  out : ∀ i (h : i < H.length),
    I (G.B + 1 + 2 * i) = (H[i]).1 ∧ I (G.B + 2 + 2 * i) = (H[i]).2
  inp : ∀ z, 0 ≤ z → z < G.B → I z = G.I0 z

lemma OutOK.congr {G : Par} {H : List (ℕ × ℕ)} {Pt Pt' : ℕ → ℤ} {I I' : ℤ → ℤ}
    (h : OutOK G H Pt I) (h26 : Pt' 26 = Pt 26) (h27 : Pt' 27 = Pt 27)
    (hI : ∀ z, 0 ≤ z → I' z = I z) : OutOK G H Pt' I' := by
  have hB := G.hB
  refine ⟨h26.trans h.p26, h27.trans h.p27, ?_, fun i hi => ?_, fun z hz hz' => ?_⟩
  · rw [hI _ hB]; exact h.len
  · rw [hI _ (by omega), hI _ (by omega)]; exact h.out i hi
  · rw [hI _ hz]; exact h.inp z hz hz'

structure Sim (G : Par) (σ : AS) (R : ℕ → ℝ) (Pt : ℕ → ℤ) (M : ℤ → ℝ) (I : ℤ → ℤ) :
    Prop where
  con : Consts G R Pt
  p14 : Pt 14 = if σ.bad then 1 else 0
  p15 : Pt 15 = if σ.a then 1 else 0
  me : ∀ u, 1 ≤ u → u ≤ G.n → M (u : ℤ) = σ.e u
  mc : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ)) = σ.c u
  mf : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 1) = if σ.f u then 1 else 0
  ms : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 2) = σ.s u
  md : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 3) = 0
  out : OutOK G σ.H Pt I

/-- The loop registers are preserved. -/
def Keep (Pt Pt' : ℕ → ℤ) : Prop := ∀ r, 22 ≤ r → r ≤ 25 → Pt' r = Pt r

lemma Keep.trans {a b c : ℕ → ℤ} (h : Keep a b) (h' : Keep b c) : Keep a c :=
  fun r h1 h2 => (h' r h1 h2).trans (h r h1 h2)

/-- The conclusion of an operation block: control at `pc'`, cursor `cur'`, state `σ'`. -/
def Post (G : Par) (σ' : AS) (pc' cur' : ℕ) (Pt : ℕ → ℤ) (st : State) : Prop :=
  ∃ R' Pt' M' I', st = mk pc' R' Pt' M' I' cur' ∧ Sim G σ' R' Pt' M' I' ∧ Keep Pt Pt'

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

/-- `p`-computation part of `gblock`. -/
lemma gblock_p (hP : At P pc (gblock pc)) (h0 : R 0 = 0) (h2 : R 2 = 1) (h3 : R 3 = 1 / 2)
    (c' : ℕ) (η : ℝ) (τ ε : ℝ) (h4 : R 4 = τ) (h5 : R 5 = ε / 4) (hM : M (Pt 10) = η)
    (h8 : R 8 = c') (k : ℕ) (Q : State → Prop)
    (H : ∀ R' : ℕ → ℝ, (∀ r, r ≤ 7 → R' r = R r) → R' 13 = p0val τ ε η c' →
      To P t k (mk (pc + 22) R' Pt M I cur) Q) :
    To P t (k + 13) (mk (pc + 9) R Pt M I cur) Q := by
  refine i_load (hP 9 (by simp [gblock])) ?_
  refine i_add (hP 10 (by simp [gblock])) ?_
  refine i_sub (hP 11 (by simp [gblock])) ?_
  refine i_mul (hP 12 (by simp [gblock])) ?_
  refine i_sub (hP 13 (by simp [gblock])) ?_
  by_cases hs : 0 ≤ τ + η - c'
  · refine i_jle_t (hP 14 (by simp [gblock])) ?_ ?_
    · simp [Function.update_apply, h0, h4, h8, hM]; linarith
    refine To.mono (k := k + 3) ?_ (by omega)
    refine i_sub (hP 19 (by simp [gblock])) ?_
    refine i_exp (hP 20 (by simp [gblock])) ?_
    refine i_mul (hP 21 (by simp [gblock])) ?_
    refine H _ ?_ ?_
    · intro r hr
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · unfold p0val
      rw [if_pos hs]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h0, h3, h4, h5, h8, hM]
      rw [mul_one_div, zero_sub]
  · refine i_jle_f (hP 14 (by simp [gblock])) ?_ ?_
    · simp [Function.update_apply, h0, h4, h8, hM]
      push Not at hs; linarith
    refine To.mono (k := k + 4) ?_ (by omega)
    refine i_exp (hP 15 (by simp [gblock])) ?_
    refine i_mul (hP 16 (by simp [gblock])) ?_
    refine i_sub (hP 17 (by simp [gblock])) ?_
    refine i_pjle_t (hP 18 (by simp [gblock])) le_rfl ?_
    refine H _ ?_ ?_
    · intro r hr
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · unfold p0val
      rw [if_neg hs]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h2, h3, h4, h5, h8, hM]
      rw [mul_one_div]

lemma sim_vertex (hS : Sim G σ R Pt M I) (u : ℕ) (hu : 1 ≤ u) (c' s' : ℕ) (f' bad' : Bool)
    {R' : ℕ → ℝ} {Pt' : ℕ → ℤ} {I' : ℤ → ℤ}
    (hR : ∀ r, r ≤ 6 → R' r = R r)
    (hP : ∀ r, r ≤ 9 ∨ r = 29 ∨ r = 15 ∨ r = 26 ∨ r = 27 → Pt' r = Pt r)
    (h14 : Pt' 14 = if bad' then 1 else 0)
    (hI : ∀ z : ℤ, I' z = if z = -4 * (u : ℤ) then (c' : ℤ)
        else if z = -4 * (u : ℤ) + 1 then (if f' then 1 else 0)
        else if z = -4 * (u : ℤ) + 2 then (s' : ℤ) else I z) :
    Sim G (AS.mk σ.e (Function.update σ.c u c') (Function.update σ.f u f')
      (Function.update σ.s u s') σ.H σ.a bad') R' Pt' M I' := by
  refine ⟨hS.con.congr hR (fun r hr => hP r (by omega)), h14, ?_, hS.me, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 15 (by omega)]; exact hS.p15
  · intro w hw hwn
    by_cases h : w = u
    · subst h
      rw [hI, if_pos rfl]; simp
    · rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega), hS.mc w hw hwn]
      simp [h]
  · intro w hw hwn
    by_cases h : w = u
    · subst h
      rw [hI, if_neg (by omega), if_pos rfl]; simp
    · rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega), hS.mf w hw hwn]
      simp [h]
  · intro w hw hwn
    by_cases h : w = u
    · subst h
      rw [hI, if_neg (by omega), if_neg (by omega), if_pos rfl]; simp
    · rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega), hS.ms w hw hwn]
      simp [h]
  · intro w hw hwn
    rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hS.md w hw hwn
  · refine hS.out.congr (hP 26 (by omega)) (hP 27 (by omega)) (fun z hz => ?_)
    rw [hI, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma gblock_spec (hP : At P pc (gblock pc)) (hS : Sim G σ R Pt M I) (u a L s' : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (h10 : Pt 10 = u) (h11 : Pt 11 = a) (h12 : Pt 12 = L)
    (h13 : Pt 13 = s') :
    To P t 39 (mk pc R Pt M I cur)
      (Post G (gstep G.D G.Dh G.τ G.ε u a L s' (t cur) σ) (pc + 39) (cur + 1) Pt) := by
  have hc := hS.con
  refine i_pmul (hP 0 (by simp [gblock])) ?_
  refine i_psub (hP 1 (by simp [gblock])) ?_
  refine i_padd (hP 2 (by simp [gblock])) ?_
  refine i_padd (hP 3 (by simp [gblock])) ?_
  refine i_istore (hP 4 (by simp [gblock])) ?_
  refine i_draw (hP 5 (by simp [gblock])) ?_
  refine i_iload (hP 6 (by simp [gblock])) ?_
  refine i_padd (hP 7 (by simp [gblock])) ?_
  refine i_toReal (hP 8 (by simp [gblock])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p6, hc.p7,
    hc.p8, h10, h11, h13]
  have e0 : (0 : ℤ) - 4 * (u : ℤ) = -4 * (u : ℤ) := by ring
  rw [e0]
  have ec : (if (-4 * (u : ℤ)) = -4 * (u : ℤ) + 2 then (s' : ℤ) else I (-4 * (u : ℤ)))
      = σ.c u := by
    rw [if_neg (by omega), hS.mc u hu hun]
  rw [ec, show ((σ.c u : ℤ) + (a : ℤ)) = ((σ.c u + a : ℕ) : ℤ) by push_cast; ring]
  generalize hc' : σ.c u + a = c'
  refine gblock_p (k := 17) hP ?_ ?_ ?_ c' (σ.e u) G.τ G.ε ?_ ?_ ?_ ?_ _ ?_
  · simp [Function.update_apply, hc.r0]
  · simp [Function.update_apply, hc.r2]
  · simp [Function.update_apply, hc.r3]
  · simp [Function.update_apply, hc.r4]
  · simp [Function.update_apply, hc.r5]
  · simp only [Function.update_apply, Nat.reduceEqDiff, if_false, h10]
    exact hS.me u hu hun
  · simp
  intro R1 hR1 h13p
  have r12 : R1 2 = 1 := by rw [hR1 2 (by omega)]; simp [Function.update_apply, hc.r2]
  have r17 : R1 7 = (t cur : ℝ) := by rw [hR1 7 (by omega)]; simp [Function.update_apply]
  have r1c : ∀ r, r ≤ 6 → R1 r = R r := by
    intro r hr
    rw [hR1 r (by omega)]
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  refine i_sub (hP 22 (by simp [gblock])) ?_
  refine i_log (hP 23 (by simp [gblock])) ?_
  refine i_toReal (hP 24 (by simp [gblock])) ?_
  refine i_mul (hP 25 (by simp [gblock])) ?_
  refine i_exp (hP 26 (by simp [gblock])) ?_
  refine i_sub (hP 27 (by simp [gblock])) ?_
  refine i_iload (hP 28 (by simp [gblock])) ?_
  generalize hR2 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update R1 11 (R1 2 - R1 13)) 11 _) 14 _) 11 _) 11 _) 15 _ = R2
  have r2q : R2 15 = qval (p0val G.τ G.ε (σ.e u) c') L := by
    rw [← hR2]
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, r12, h13p, h12,
      hc.p0, hc.p6, hc.p7, hc.p8, qval, Int.cast_natCast]
  have r27 : R2 7 = (t cur : ℝ) := by
    rw [← hR2]; simp [Function.update_apply, r17]
  have r2c : ∀ r, r ≤ 6 → R2 r = R r := by
    intro r hr
    rw [← hR2]
    simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact r1c r hr
  have ef : (if (-4 * (u : ℤ) + 1) = -4 * (u : ℤ) + 2 then (s' : ℤ) else I (-4 * (u : ℤ) + 1))
      = if σ.f u then 1 else 0 := by
    rw [if_neg (by omega), hS.mf u hu hun]
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, ef]
  have hg : gstep G.D G.Dh G.τ G.ε u a L s' (t cur) σ
      = br G.D G.Dh u a (decide ((t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L))
        { σ with s := Function.update σ.s u s' } := by
    unfold gstep; rw [hc']
  rw [hg]
  by_cases hf : σ.f u = true
  · refine i_pjle_t (hP 29 (by simp [gblock])) ?_ (To.done ?_)
    · simp [Function.update_apply, hc.p6, hf]
    refine ⟨_, _, _, _, rfl, ?_, ?_⟩
    · have hbr : br G.D G.Dh u a (decide ((t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L))
          { σ with s := Function.update σ.s u s' }
          = AS.mk σ.e (Function.update σ.c u (σ.c u)) (Function.update σ.f u true)
              (Function.update σ.s u s') σ.H σ.a σ.bad := by
        unfold br
        rw [if_pos (show ({ σ with s := Function.update σ.s u s' } : AS).f u = true from hf),
          ← hf, Function.update_eq_self, Function.update_eq_self]
      rw [hbr]
      refine sim_vertex hS u hu _ _ _ _ r2c ?_ ?_ ?_
      · intro r hr
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_false]
        exact hS.p14
      · intro z
        simp only [Function.update_apply]
        by_cases h2 : z = -4 * (u : ℤ) + 2
        · subst h2
          rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
        rw [if_neg h2]
        by_cases h0 : z = -4 * (u : ℤ)
        · subst h0; rw [if_pos rfl, hS.mc u hu hun]
        rw [if_neg h0]
        by_cases h1 : z = -4 * (u : ℤ) + 1
        · subst h1; rw [if_pos rfl, hS.mf u hu hun, hf]; simp
        rw [if_neg h1]
    · intro r h1 h2
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
  have hf' : σ.f u = false := by simpa using hf
  refine i_pjle_f (hP 29 (by simp [gblock])) ?_ ?_
  · simp [Function.update_apply, hc.p6, hf']
  refine i_istore (hP 30 (by simp [gblock])) ?_
  refine i_sub (hP 31 (by simp [gblock])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
  have hbr : ∀ b : Bool, br G.D G.Dh u a b { σ with s := Function.update σ.s u s' }
      = AS.mk σ.e (Function.update σ.c u c') (Function.update σ.f u b)
          (Function.update σ.s u s') σ.H σ.a
          (σ.bad || (b && decide (c' < G.D)) || (!b && decide (G.Dh ≤ c'))) := by
    intro b
    unfold br
    rw [if_neg (show ¬ ({ σ with s := Function.update σ.s u s' } : AS).f u = true from hf)]
    simp only [hc']
  rw [hbr]
  have hIfin : ∀ (fl : ℤ) (z : ℤ),
      Function.update (Function.update (Function.update I (-4 * (u : ℤ) + 2) (s' : ℤ))
        (-4 * (u : ℤ)) (c' : ℤ)) (-4 * (u : ℤ) + 1) fl z
      = if z = -4 * (u : ℤ) then (c' : ℤ) else if z = -4 * (u : ℤ) + 1 then fl
        else if z = -4 * (u : ℤ) + 2 then (s' : ℤ) else I z := by
    intro fl z
    simp only [Function.update_apply]
    by_cases h1 : z = -4 * (u : ℤ) + 1
    · subst h1
      rw [if_pos rfl, if_neg (show ¬ (-4 * (u : ℤ) + 1 = -4 * (u : ℤ)) by omega), if_pos rfl]
    rw [if_neg h1]
    by_cases h0 : z = -4 * (u : ℤ)
    · rw [if_pos h0, if_pos h0]
    rw [if_neg h0, if_neg h0, if_neg h1]
  have hsub : (R2 7 - R2 15 ≤ 0) ↔ ((t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L) := by
    rw [r27, r2q, sub_nonpos]
  have r3c : ∀ x : ℝ, ∀ r, r ≤ 6 → Function.update R2 16 x r = R r := by
    intro x r hr
    rw [Function.update_of_ne (by omega)]; exact r2c r hr
  by_cases hx : (t cur : ℝ) ≤ qval (p0val G.τ G.ε (σ.e u) c') L
  · rw [decide_eq_true hx]
    refine i_jle_t (hP 32 (by simp [gblock])) ?_ ?_
    · rw [Function.update_self]; exact hsub.2 hx
    refine i_istore (hP 36 (by simp [gblock])) ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p6]
    by_cases hD : G.D ≤ c'
    · refine i_pjle_t (hP 37 (by simp [gblock])) ?_ (To.done ?_)
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p2]
        exact_mod_cast hD
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 1)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · simp only [Function.update_apply, Nat.reduceEqDiff, if_false]
          rw [hS.p14]
          simp [show ¬ c' < G.D by omega]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
    · refine i_pjle_f (hP 37 (by simp [gblock])) ?_ ?_
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p2]
        exact_mod_cast hD
      refine i_pset (hP 38 (by simp [gblock])) (To.done ?_)
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 1)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · rw [Function.update_self]
          simp [show c' < G.D by omega]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
  · rw [decide_eq_false hx]
    refine i_jle_f (hP 32 (by simp [gblock])) ?_ ?_
    · rw [Function.update_self]; exact fun h => hx (hsub.1 h)
    refine i_istore (hP 33 (by simp [gblock])) ?_
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0]
    by_cases hD : G.Dh ≤ c'
    · refine i_pjle_t (hP 34 (by simp [gblock])) ?_ ?_
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p3]
        exact_mod_cast hD
      refine i_pset (hP 38 (by simp [gblock])) (To.done ?_)
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 0)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · rw [Function.update_self]
          simp [hD]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
    · refine i_pjle_f (hP 34 (by simp [gblock])) ?_ ?_
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p3]
        exact_mod_cast hD
      refine i_pjle_t (hP 35 (by simp [gblock])) le_rfl (To.done ?_)
      refine ⟨_, _, _, _, rfl, ?_, ?_⟩
      · refine sim_vertex hS u hu _ _ _ _ (r3c _) ?_ ?_ (hIfin 0)
        · intro r hr
          simp only [Function.update_apply]
          repeat rw [if_neg (by omega)]
        · simp only [Function.update_apply, Nat.reduceEqDiff, if_false]
          rw [hS.p14]
          simp [hD]
      · intro r h1 h2
        simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]

end NodeStableProj.Dev.Prog
end

section
/-! The blocks and loops of the program. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

lemma Sim.ptr (hS : Sim G σ R Pt M I) {Pt' : ℕ → ℤ}
    (h : ∀ r, r ≤ 9 ∨ r = 14 ∨ r = 15 ∨ r = 26 ∨ r = 27 ∨ r = 29 → Pt' r = Pt r) :
    Sim G σ R Pt' M I := by
  refine ⟨hS.con.congr (fun _ _ => rfl) (fun r hr => h r (by omega)), ?_, ?_, hS.me, hS.mc,
    hS.mf, hS.ms, hS.md, hS.out.congr (h 26 (by omega)) (h 27 (by omega)) (fun _ _ => rfl)⟩
  · rw [h 14 (by omega)]; exact hS.p14
  · rw [h 15 (by omega)]; exact hS.p15

lemma Post.weaken {σ' : AS} {pc' cur' : ℕ} {Pt0 Pt1 : ℕ → ℤ} {st : State}
    (h : Post G σ' pc' cur' Pt1 st) (hk : Keep Pt0 Pt1) : Post G σ' pc' cur' Pt0 st := by
  obtain ⟨R', Pt', M', I', e, hS, hk'⟩ := h
  exact ⟨R', Pt', M', I', e, hS, hk.trans hk'⟩

/-! ### Operation blocks -/

lemma skip_spec (hP : At P pc (skipB pc)) (hS : Sim G σ R Pt M I) (u r : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (h10 : Pt 10 = u) (h13 : Pt 13 = r) :
    To P t 47 (mk pc R Pt M I cur)
      (Post G (tstep G.D G.Dh G.τ G.ε (.skip u r) (t cur) σ) (pc + 47) (cur + 1) Pt) := by
  have hc := hS.con
  unfold skipB at hP
  have hA := hP.left
  have hB : At P (pc + 8) (gblock (pc + 8)) := hP.right rfl
  refine i_pmul (hA 0 (by simp)) ?_
  refine i_psub (hA 1 (by simp)) ?_
  refine i_padd (hA 2 (by simp)) ?_
  refine i_iload (hA 3 (by simp)) ?_
  refine i_pset (hA 4 (by simp)) ?_
  refine i_pset (hA 5 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p7, hc.p8,
    h10]
  have e0 : (0 : ℤ) - 4 * (u : ℤ) + 2 = -4 * (u : ℤ) + 2 := by ring
  rw [e0, hS.ms u hu hun]
  have key : ∀ Pt1 : ℕ → ℤ, (∀ q, q ≠ 21 → q ≠ 18 → q ≠ 28 → q ≠ 12 → q ≠ 11 → Pt1 q = Pt q) →
      Pt1 11 = ((0 : ℕ) : ℤ) → Pt1 12 = ((r - σ.s u : ℕ) : ℤ) →
      To P t 39 (mk (pc + 8) R Pt1 M I cur)
        (Post G (tstep G.D G.Dh G.τ G.ε (.skip u r) (t cur) σ) (pc + 47) (cur + 1) Pt) := by
    intro Pt1 h1 h11 h12
    have hS1 : Sim G σ R Pt1 M I :=
      hS.ptr (fun q hq => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))
    have := gblock_spec (t := t) (cur := cur) hB hS1 u 0 (r - σ.s u) r hu hun
      (by rw [h1 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h10) h11 h12
      (by rw [h1 13 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h13)
    refine this.trans (k2 := 0) (fun st h => To.done ?_) (by omega)
    exact h.weaken (fun q h2 h3 => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))
  by_cases h : r ≤ σ.s u
  · refine To.mono (k := 39 + 1) (i_pjle_t (hA 6 (by simp)) ?_ ?_) (by omega)
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h13]
      exact_mod_cast h
    refine key _ ?_ ?_ ?_
    · intro q h1 h2 h3 h4 h5
      simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    · simp [Function.update_apply]
    · simp [Function.update_apply, Nat.sub_eq_zero_of_le h]
  · refine To.mono (k := 39 + 1 + 1) (i_pjle_f (hA 6 (by simp)) ?_ ?_) (by omega)
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h13]
      exact_mod_cast h
    refine i_psub (hA 7 (by simp)) ?_
    refine key _ ?_ ?_ ?_
    · intro q h1 h2 h3 h4 h5
      simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    · simp [Function.update_apply]
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, h13]
      omega

lemma proc_spec (hP : At P pc (procBk pc)) (hS : Sim G σ R Pt M I) (u : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (h10 : Pt 10 = u) :
    To P t 46 (mk pc R Pt M I cur)
      (Post G (tstep G.D G.Dh G.τ G.ε (.procB u) (t cur) σ) (pc + 46) (cur + 1) Pt) := by
  have hc := hS.con
  unfold procBk at hP
  have hA := hP.left
  have hB : At P (pc + 7) (gblock (pc + 7)) := hP.right rfl
  refine i_pmul (hA 0 (by simp)) ?_
  refine i_psub (hA 1 (by simp)) ?_
  refine i_padd (hA 2 (by simp)) ?_
  refine i_iload (hA 3 (by simp)) ?_
  refine i_pinc (hA 4 (by simp)) ?_
  refine i_pset (hA 5 (by simp)) ?_
  refine i_pcopy (hA 6 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p7, hc.p8,
    h10]
  have e0 : (0 : ℤ) - 4 * (u : ℤ) + 2 = -4 * (u : ℤ) + 2 := by ring
  rw [e0, hS.ms u hu hun]
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update Pt 21 _) 18 _) 18 _) 13 _) 13 _) 12 _)
    11 _ = Pt1
  have h1 : ∀ q, q ≠ 21 → q ≠ 18 → q ≠ 13 → q ≠ 12 → q ≠ 11 → Pt1 q = Pt q := by
    intro q h1 h2 h3 h4 h5
    rw [← hPt1]
    simp only [Function.update_apply, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  have hS1 : Sim G σ R Pt1 M I :=
    hS.ptr (fun q hq => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))
  have := gblock_spec (t := t) (cur := cur) hB hS1 u (aval σ) 1 (σ.s u + 1) hu hun
    (by rw [h1 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h10)
    (by rw [← hPt1]
        simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
        rw [hS.p15]; unfold aval; split <;> simp)
    (by rw [← hPt1]; simp [Function.update_apply])
    (by rw [← hPt1]; simp [Function.update_apply])
  refine this.trans (k2 := 0) (fun st h => To.done ?_) (by omega)
  exact h.weaken (fun q h2 h3 => h1 q (by omega) (by omega) (by omega) (by omega) (by omega))

lemma sim_eta (hS : Sim G σ R Pt M I) (i : ℕ) (hi : 1 ≤ i) (val : ℝ)
    {R' : ℕ → ℝ} {Pt' : ℕ → ℤ} (hR : ∀ r, r ≤ 6 → R' r = R r)
    (hP : ∀ r, r ≤ 9 ∨ r = 14 ∨ r = 15 ∨ r = 26 ∨ r = 27 ∨ r = 29 → Pt' r = Pt r) :
    Sim G (setEta i val σ) R' Pt' (Function.update M (i : ℤ) val)
      (Function.update I (-4 * (i : ℤ) + 2) 1) := by
  refine ⟨hS.con.congr hR (fun r hr => hP r (by omega)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP 14 (by omega)]; exact hS.p14
  · rw [hP 15 (by omega)]; exact hS.p15
  · intro u hu hun
    show Function.update M (i : ℤ) val (u : ℤ) = Function.update σ.e i val u
    by_cases h : u = i
    · subst h; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne h]; exact hS.me u hu hun
  · intro u hu hun
    rw [Function.update_of_ne (by omega)]; exact hS.mc u hu hun
  · intro u hu hun
    rw [Function.update_of_ne (by omega)]; exact hS.mf u hu hun
  · intro u hu hun
    show _ = ((Function.update σ.s i 1 u : ℕ) : ℤ)
    by_cases h : u = i
    · subst h; simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne h]; exact hS.ms u hu hun
  · intro u hu hun
    rw [Function.update_of_ne (by omega)]; exact hS.md u hu hun
  · refine hS.out.congr (hP 26 (by omega)) (hP 27 (by omega)) (fun z hz => ?_)
    rw [Function.update_of_ne (by omega)]

lemma eta_spec (hP : At P pc (etaB pc)) (hS : Sim G σ R Pt M I) (i : ℕ)
    (hi : 1 ≤ i) (h22 : Pt 22 = i) :
    To P t 17 (mk pc R Pt M I cur)
      (Post G (tstep G.D G.Dh G.τ G.ε (.eta i) (t cur) σ) (pc + 17) (cur + 1) Pt) := by
  have hc := hS.con
  have key : ∀ R1 : ℕ → ℝ, (∀ r, r ≤ 6 → R1 r = R r) → R1 11 = lapInv (2 / G.ε) (t cur) →
      To P t 5 (mk (pc + 12) R1 Pt M I (cur + 1))
        (Post G (tstep G.D G.Dh G.τ G.ε (.eta i) (t cur) σ) (pc + 17) (cur + 1) Pt) := by
    intro R1 h1 h11
    refine i_store (hP 12 (by simp [etaB])) ?_
    refine i_pmul (hP 13 (by simp [etaB])) ?_
    refine i_psub (hP 14 (by simp [etaB])) ?_
    refine i_padd (hP 15 (by simp [etaB])) ?_
    refine i_istore (hP 16 (by simp [etaB])) (To.done ?_)
    simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
    refine ⟨_, _, _, _, rfl, ?_, ?_⟩
    · have e0 : Pt 0 - Pt 8 * Pt 22 + Pt 7 = -4 * (i : ℤ) + 2 := by
        rw [hc.p0, hc.p7, hc.p8, h22]; ring
      rw [e0, hc.p6, h22, h11]
      refine sim_eta hS i hi _ h1 (fun q hq => ?_)
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · intro q h2 h3
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
  refine i_draw (hP 0 (by simp [etaB])) ?_
  refine i_sub (hP 1 (by simp [etaB])) ?_
  have hlap : lapInv (2 / G.ε) (t cur) = if ((t cur : ℝ)) < 1 / 2 then
      2 / G.ε * Real.log (2 * (t cur : ℝ))
      else -(2 / G.ε * Real.log (2 * (1 - (t cur : ℝ)))) := rfl
  by_cases h : (t cur : ℝ) < 1 / 2
  · refine i_jle_f (hP 2 (by simp [etaB])) ?_ ?_
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r3]
      linarith
    refine To.mono (k := 5 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_add (hP 3 (by simp [etaB])) ?_
    refine i_log (hP 4 (by simp [etaB])) ?_
    refine i_mul (hP 5 (by simp [etaB])) ?_
    refine i_pjle_t (hP 6 (by simp [etaB])) le_rfl ?_
    refine key _ (fun r hr => ?_) ?_
    · simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · rw [hlap, if_pos h]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r6]
      rw [two_mul (t cur : ℝ)]
  · refine i_jle_t (hP 2 (by simp [etaB])) ?_ ?_
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r3]
      linarith [not_lt.1 h]
    refine To.mono (k := 5 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_sub (hP 7 (by simp [etaB])) ?_
    refine i_add (hP 8 (by simp [etaB])) ?_
    refine i_log (hP 9 (by simp [etaB])) ?_
    refine i_mul (hP 10 (by simp [etaB])) ?_
    refine i_sub (hP 11 (by simp [etaB])) ?_
    refine key _ (fun r hr => ?_) ?_
    · simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
    · rw [hlap, if_neg h]
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.r0, hc.r2, hc.r6,
        zero_sub]
      rw [two_mul (1 - (t cur : ℝ))]

/-! ### Appending to the output -/

lemma outOK_append {G : Par} {H : List (ℕ × ℕ)} {Pt Pt' : ℕ → ℤ} {I : ℤ → ℤ}
    (h : OutOK G H Pt I) (u v : ℕ) (h26 : Pt' 26 = Pt 26 + 2) (h27 : Pt' 27 = Pt 27 + 1) :
    OutOK G (H ++ [(u, v)]) Pt' (Function.update (Function.update (Function.update I
      (Pt 26) (u : ℤ)) (Pt 26 + 1) (v : ℤ)) G.B (Pt 27 + 1)) := by
  have hB := G.hB
  have e26 := h.p26
  have e27 := h.p27
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h26, e26]; simp; ring
  · rw [h27, e27]; simp
  · rw [Function.update_self, e27]; simp
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rw [Function.update_of_ne (show G.B + 1 + 2 * (i : ℤ) ≠ G.B by omega),
      Function.update_of_ne (show G.B + 2 + 2 * (i : ℤ) ≠ G.B by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
    · rw [List.getElem_append_left hi']
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h.out i hi'
    · subst hi'
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      constructor
      · rw [Function.update_of_ne (by omega),
          show G.B + 1 + 2 * (H.length : ℤ) = Pt 26 by omega, Function.update_self]
      · rw [show G.B + 2 + 2 * (H.length : ℤ) = Pt 26 + 1 by omega, Function.update_self]
  · intro z hz hzB
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact h.inp z hz hzB

lemma append_cells {G : Par} {H : List (ℕ × ℕ)} {Pt : ℕ → ℤ} {I : ℤ → ℤ}
    (h : OutOK G H Pt I) (a b c : ℤ) (z : ℤ) (hz : z < 0) :
    Function.update (Function.update (Function.update I (Pt 26) a) (Pt 26 + 1) b) G.B c z
      = I z := by
  have hB := G.hB
  have := h.p26
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

lemma add_spec (hP : At P pc (addBk pc)) (hS : Sim G σ R Pt M I) (u v : ℕ)
    (hu : 1 ≤ u) (hun : u ≤ G.n) (hv : 1 ≤ v) (hvn : v ≤ G.n)
    (h24 : Pt 24 = u) (h25 : Pt 25 = v) :
    To P t 18 (mk pc R Pt M I cur) (Post G (pre u v σ) (pc + 18) cur Pt) := by
  have hc := hS.con
  have eu : (0 : ℤ) - 4 * (u : ℤ) + 1 = -4 * (u : ℤ) + 1 := by ring
  have ev : (0 : ℤ) - 4 * (v : ℤ) + 1 = -4 * (v : ℤ) + 1 := by ring
  refine i_pmul (hP 0 (by simp [addBk])) ?_
  refine i_psub (hP 1 (by simp [addBk])) ?_
  refine i_padd (hP 2 (by simp [addBk])) ?_
  refine i_iload (hP 3 (by simp [addBk])) ?_
  refine i_pmul (hP 4 (by simp [addBk])) ?_
  refine i_psub (hP 5 (by simp [addBk])) ?_
  refine i_padd (hP 6 (by simp [addBk])) ?_
  refine i_iload (hP 7 (by simp [addBk])) ?_
  refine i_pset (hP 8 (by simp [addBk])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p0, hc.p6, hc.p8,
    h24, h25]
  rw [eu, ev, hS.mf u hu hun, hS.mf v hv hvn]
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update Pt
    21 _) 16 _) 17 _) 20 _) 21 _) 16 _) 17 _) 19 _) 15 _ = Pt1
  have h1 : ∀ q, q ≠ 21 → q ≠ 16 → q ≠ 17 → q ≠ 20 → q ≠ 19 → q ≠ 15 → Pt1 q = Pt q := by
    intro q a1 a2 a3 a4 a5 a6
    rw [← hPt1]
    simp only [Function.update_apply, if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5,
      if_neg a6]
  have h20 : Pt1 20 = if σ.f u then 1 else 0 := by
    rw [← hPt1]; simp [Function.update_apply]
  have h19 : Pt1 19 = if σ.f v then 1 else 0 := by
    rw [← hPt1]; simp [Function.update_apply]
  have h15 : Pt1 15 = 0 := by rw [← hPt1]; simp
  have h6 : Pt1 6 = 1 := by
    rw [h1 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc.p6
  have no : ∀ pcc : ℕ, pcc = pc + 18 → (!σ.f u && !σ.f v) = false →
      Post G (pre u v σ) (pc + 18) cur Pt (mk pcc R Pt1 M I cur) := by
    intro pcc e hf
    subst e
    refine ⟨_, _, _, _, rfl, ?_, ?_⟩
    · have : pre u v σ = AS.mk σ.e σ.c σ.f σ.s σ.H false σ.bad := by
        unfold pre; rw [hf]; rfl
      rw [this]
      refine ⟨hS.con.congr (fun _ _ => rfl) (fun r hr => h1 r (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)), ?_, ?_, hS.me, hS.mc, hS.mf, hS.ms, hS.md, ?_⟩
      · rw [h1 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hS.p14
      · simpa using h15
      · exact hS.out.congr
          (h1 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (h1 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (fun _ _ => rfl)
    · intro q a1 a2
      exact h1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hfu : σ.f u = true
  · refine i_pjle_t (hP 9 (by simp [addBk])) ?_ (To.done (no _ rfl (by simp [hfu])))
    rw [h6, h20, if_pos hfu]
  refine i_pjle_f (hP 9 (by simp [addBk])) ?_ ?_
  · rw [h6, h20, if_neg hfu]; omega
  by_cases hfv : σ.f v = true
  · refine i_pjle_t (hP 10 (by simp [addBk])) ?_ (To.done (no _ rfl (by simp [hfv])))
    rw [h6, h19, if_pos hfv]
  refine i_pjle_f (hP 10 (by simp [addBk])) ?_ ?_
  · rw [h6, h19, if_neg hfv]; omega
  have hf : (!σ.f u && !σ.f v) = true := by
    simp only [Bool.not_eq_true] at hfu hfv; simp [hfu, hfv]
  have k1 : ∀ q, q ≠ 21 → q ≠ 16 → q ≠ 17 → q ≠ 20 → q ≠ 19 → q ≠ 15 → Pt1 q = Pt q := h1
  have p24 : Pt1 24 = u := by
    rw [k1 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h24
  have p25 : Pt1 25 = v := by
    rw [k1 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h25
  have p26 : Pt1 26 = Pt 26 :=
    k1 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have p27 : Pt1 27 = Pt 27 :=
    k1 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have p7 : Pt1 7 = 2 := by
    rw [k1 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc.p7
  have p1 : Pt1 1 = G.B := by
    rw [k1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc.p1
  refine i_pset (hP 11 (by simp [addBk])) ?_
  refine i_istore (hP 12 (by simp [addBk])) ?_
  refine i_padd (hP 13 (by simp [addBk])) ?_
  refine i_istore (hP 14 (by simp [addBk])) ?_
  refine i_padd (hP 15 (by simp [addBk])) ?_
  refine i_pinc (hP 16 (by simp [addBk])) ?_
  refine i_istore (hP 17 (by simp [addBk])) (To.done ?_)
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, p24, p25, p26, p27,
    h6, p7, p1]
  refine ⟨_, _, _, _, rfl, ?_, ?_⟩
  · have : pre u v σ = AS.mk σ.e σ.c σ.f σ.s (σ.H ++ [(u, v)]) true σ.bad := by
      unfold pre; rw [hf]; rfl
    rw [this]
    have fr : ∀ q, q ≤ 9 ∨ q = 14 ∨ q = 29 →
        Function.update (Function.update (Function.update (Function.update Pt1 15 1) 28
          (Pt 26 + 1)) 26 (Pt 26 + 2)) 27 (Pt 27 + 1) q = Pt q := by
      intro q hq
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
      exact k1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨hS.con.congr (fun _ _ => rfl) (fun r hr => fr r (by omega)), ?_, ?_, hS.me, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [fr 14 (by omega)]; exact hS.p14
    · simp [Function.update_apply]
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.mc w hw hwn
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.mf w hw hwn
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.ms w hw hwn
    · intro w hw hwn
      rw [append_cells hS.out _ _ _ _ (by omega)]; exact hS.md w hw hwn
    · refine outOK_append hS.out u v ?_ ?_
      · simp [Function.update_apply]
      · simp [Function.update_apply]
  · intro q a1 a2
    simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact k1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### Loops -/

def LoopPost (G : Par) (σ' : AS) (pc' cur' : ℕ) (st : State) : Prop :=
  ∃ R' Pt' M' I', st = mk pc' R' Pt' M' I' cur' ∧ Sim G σ' R' Pt' M' I'

lemma trun_append (D Dh : ℕ) (τ ε : ℝ) (t : ℕ → unitInterval) (a b : List AOp) (i : ℕ)
    (σ : AS) :
    trun D Dh τ ε t (a ++ b) i σ =
      trun D Dh τ ε t b (i + a.length) (trun D Dh τ ε t a i σ) := by
  induction a generalizing i σ with
  | nil => rfl
  | cons o a ih =>
    simp only [List.cons_append, trun, List.length_cons]
    rw [ih]; congr 1; omega

lemma etaLoop_spec (hP : At P pc (etaLoop pc)) (k : ℕ) :
    ∀ (i : ℕ), 1 ≤ i → i + k = G.n + 1 → ∀ (σ : AS) R Pt M I cur,
      Sim G σ R Pt M I → Pt 22 = i →
      To P t (20 * k + 1) (mk pc R Pt M I cur)
        (LoopPost G (trun G.D G.Dh G.τ G.ε t ((List.range' i k).map AOp.eta) cur σ) (pc + 20)
          (cur + k)) := by
  unfold etaLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (etaB (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  have hT : At P (pc + 18) [c_ (.pinc 22), c_ (.pjle 0 0 pc)] := hR.right rfl
  induction k with
  | zero =>
    intro i _ hik σ R Pt M I cur hS h22
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    rw [hS.con.p29, h22]; omega
  | succ k ih =>
    intro i hi hik σ R Pt M I cur hS h22
    refine To.mono (k := (17 + (20 * k + 1 + 1 + 1)) + 1) (i_pjle_f (hA 0 (by simp)) ?_ ?_)
      (by omega)
    · rw [hS.con.p29, h22]; omega
    refine (eta_spec hBd hS i hi h22).trans (fun st h => ?_) le_rfl
    obtain ⟨R1, Pt1, M1, I1, rfl, hS1, hk⟩ := h
    refine i_pinc (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h22' : Function.update Pt1 22 (Pt1 22 + 1) 22 = ((i + 1 : ℕ) : ℤ) := by
      rw [Function.update_self, hk 22 le_rfl (by omega), h22]; simp
    have := ih (i + 1) (by omega) (by omega) _ R1 (Function.update Pt1 22 (Pt1 22 + 1)) M1 I1
      (cur + 1) (hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)) h22'
    rw [show cur + (k + 1) = cur + 1 + k by omega]
    exact this

lemma finLoop_spec (hP : At P pc (finLoop pc)) (k : ℕ) :
    ∀ (i : ℕ), 1 ≤ i → i + k = G.n + 1 → ∀ (σ : AS) R Pt M I cur,
      Sim G σ R Pt M I → Pt 22 = i →
      To P t (52 * k + 1) (mk pc R Pt M I cur)
        (LoopPost G (trun G.D G.Dh G.τ G.ε t
          ((List.range' i k).map fun u => AOp.skip u G.n) cur σ) (pc + 52) (cur + k)) := by
  unfold finLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (finBody (pc + 1) ++ [c_ (.pinc 22), c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  unfold finBody at hBd
  have hB0 := hBd.left
  have hB1 : At P (pc + 3) (skipB (pc + 3)) := hBd.right rfl
  have hT : At P (pc + 50) [c_ (.pinc 22), c_ (.pjle 0 0 pc)] := hR.right rfl
  induction k with
  | zero =>
    intro i _ hik σ R Pt M I cur hS h22
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    rw [hS.con.p29, h22]; omega
  | succ k ih =>
    intro i hi hik σ R Pt M I cur hS h22
    refine To.mono (k := (47 + (52 * k + 1 + 1 + 1)) + 1 + 1 + 1)
      (i_pjle_f (hA 0 (by simp)) ?_ ?_) (by omega)
    · rw [hS.con.p29, h22]; omega
    refine i_pcopy (hB0 0 (by simp)) ?_
    refine i_pcopy (hB0 1 (by simp)) ?_
    generalize hPt0 : Function.update (Function.update Pt 10 (Pt 22)) 13 _ = Pt0
    have h0 : ∀ q, q ≠ 10 → q ≠ 13 → Pt0 q = Pt q := by
      intro q a b; rw [← hPt0, Function.update_of_ne b, Function.update_of_ne a]
    have hS0 : Sim G σ R Pt0 M I := hS.ptr (fun r hr => h0 r (by omega) (by omega))
    have h10 : Pt0 10 = i := by
      rw [← hPt0]; simp [Function.update_apply, h22]
    have h13 : Pt0 13 = G.n := by
      rw [← hPt0]; simp [Function.update_apply, hS.con.p4]
    refine (skip_spec hB1 hS0 i G.n hi (by omega) h10 h13).trans (fun st h => ?_) le_rfl
    obtain ⟨R1, Pt1, M1, I1, rfl, hS1, hk⟩ := h
    refine i_pinc (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h22' : Function.update Pt1 22 (Pt1 22 + 1) 22 = ((i + 1 : ℕ) : ℤ) := by
      rw [Function.update_self, hk 22 le_rfl (by omega), h0 22 (by omega) (by omega), h22]
      simp
    have := ih (i + 1) (by omega) (by omega) _ R1 (Function.update Pt1 22 (Pt1 22 + 1)) M1 I1
      (cur + 1) (hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)) h22'
    rw [show cur + (k + 1) = cur + 1 + k by omega]
    exact this

lemma edgeBody_spec (hP : At P pc (edgeBody pc)) (hS : Sim G σ R Pt M I) (u v : ℕ)
    (hu : 1 ≤ u) (huv : u < v) (hvn : v ≤ G.n)
    (hIu : I (Pt 23) = u) (hIv : I (Pt 23 + 1) = v) :
    To P t 213 (mk pc R Pt M I cur) (fun st => ∃ R' Pt' M' I',
      st = mk (pc + 213) R' Pt' M' I' (cur + 4) ∧
      Sim G (trun G.D G.Dh G.τ G.ε t (edgeOps (u, v)) cur σ) R' Pt' M' I' ∧
      Pt' 23 = Pt 23) := by
  have hc := hS.con
  unfold edgeBody at hP
  have h0 := hP.left
  have r1 := hP.right (pc' := pc + 5) rfl
  have h1 := r1.left
  have r2 := r1.right (pc' := pc + 52) rfl
  have h2 := r2.left
  have r3 := r2.right (pc' := pc + 54) rfl
  have h3 := r3.left
  have r4 := r3.right (pc' := pc + 101) rfl
  have h4 := r4.left
  have r5 := r4.right (pc' := pc + 119) rfl
  have h5 := r5.left
  have r6 := r5.right (pc' := pc + 120) rfl
  have h6 := r6.left
  have r7 := r6.right (pc' := pc + 166) rfl
  have h7 := r7.left
  have h8 : At P (pc + 167) (procBk (pc + 167)) := r7.right rfl
  clear r1 r2 r3 r4 r5 r6 r7 hP
  have hun : u ≤ G.n := by omega
  have hv : 1 ≤ v := by omega
  refine i_iload (h0 0 (by simp)) ?_
  refine i_padd (h0 1 (by simp)) ?_
  refine i_iload (h0 2 (by simp)) ?_
  refine i_pcopy (h0 3 (by simp)) ?_
  refine i_psub (h0 4 (by simp)) ?_
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update Pt 24 _) 28 _) 25 _) 10 _) 13 _ = Pt1
  have f1 : ∀ q, q ≠ 24 → q ≠ 28 → q ≠ 25 → q ≠ 10 → q ≠ 13 → Pt1 q = Pt q := by
    intro q a1 a2 a3 a4 a5
    rw [← hPt1]
    simp only [Function.update_apply, if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5]
  have e24 : Pt1 24 = u := by
    rw [← hPt1]; simp [Function.update_apply, hIu]
  have e25 : Pt1 25 = v := by
    rw [← hPt1]; simp [Function.update_apply, hc.p6, hIv]
  have e10 : Pt1 10 = u := by
    rw [← hPt1]; simp [Function.update_apply, hIu]
  have e13 : Pt1 13 = ((v - 1 : ℕ) : ℤ) := by
    rw [← hPt1]; simp [Function.update_apply, hc.p6, hIv]; omega
  have e23 : Pt1 23 = Pt 23 :=
    f1 23 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hS1 : Sim G σ R Pt1 M I :=
    hS.ptr (fun r hr => f1 r (by omega) (by omega) (by omega) (by omega) (by omega))
  refine (skip_spec (cur := cur) h1 hS1 u (v - 1) hu hun e10 e13).trans (k2 := 161)
    (fun st h => ?_) (by omega)
  obtain ⟨R2, Pt2, M2, I2, rfl, hS2, hk2⟩ := h
  refine i_pcopy (h2 0 (by simp)) ?_
  refine i_pcopy (h2 1 (by simp)) ?_
  generalize hPt3 : Function.update (Function.update Pt2 10 (Pt2 25)) 13 _ = Pt3
  have f3 : ∀ q, q ≠ 10 → q ≠ 13 → Pt3 q = Pt2 q := by
    intro q a b; rw [← hPt3, Function.update_of_ne b, Function.update_of_ne a]
  have g10 : Pt3 10 = v := by
    rw [← hPt3]
    simp [Function.update_apply, hk2 25 (by omega) (by omega), e25]
  have g13 : Pt3 13 = u := by
    rw [← hPt3]
    simp [Function.update_apply, hk2 24 (by omega) (by omega), e24]
  have hS3 := hS2.ptr (Pt' := Pt3) (fun r hr => f3 r (by omega) (by omega))
  refine (skip_spec h3 hS3 v u hv hvn g10 g13).trans (k2 := 112) (fun st h => ?_) (by omega)
  obtain ⟨R4, Pt4, M4, I4, rfl, hS4, hk4⟩ := h
  have k4 : ∀ q, 22 ≤ q → q ≤ 25 → Pt4 q = Pt1 q := by
    intro q a b
    rw [hk4 q a b, f3 q (by omega) (by omega), hk2 q a b]
  refine (add_spec h4 hS4 u v hu hun hv hvn (by rw [k4 24 (by omega) (by omega), e24])
    (by rw [k4 25 (by omega) (by omega), e25])).trans (k2 := 94) (fun st h => ?_) (by omega)
  obtain ⟨R5, Pt5, M5, I5, rfl, hS5, hk5⟩ := h
  refine i_pcopy (h5 0 (by simp)) ?_
  have k5 : ∀ q, 22 ≤ q → q ≤ 25 → Pt5 q = Pt1 q := fun q a b => by rw [hk5 q a b, k4 q a b]
  have hS6 := hS5.ptr (Pt' := Function.update Pt5 10 (Pt5 24))
    (fun r hr => Function.update_of_ne (by omega) _ _)
  refine (proc_spec h6 hS6 u hu hun (by
    rw [Function.update_self, k5 24 (by omega) (by omega), e24])).trans (k2 := 47)
    (fun st h => ?_) (by omega)
  obtain ⟨R7, Pt7, M7, I7, rfl, hS7, hk7⟩ := h
  have k7 : ∀ q, 22 ≤ q → q ≤ 25 → Pt7 q = Pt1 q := fun q a b => by
    rw [hk7 q a b, Function.update_of_ne (by omega), k5 q a b]
  refine i_pcopy (h7 0 (by simp)) ?_
  have hS8 := hS7.ptr (Pt' := Function.update Pt7 10 (Pt7 25))
    (fun r hr => Function.update_of_ne (by omega) _ _)
  refine (proc_spec h8 hS8 v hv hvn (by
    rw [Function.update_self, k7 25 (by omega) (by omega), e25])).trans (k2 := 0)
    (fun st h => To.done ?_) (by omega)
  obtain ⟨R9, Pt9, M9, I9, rfl, hS9, hk9⟩ := h
  refine ⟨R9, Pt9, M9, I9, rfl, hS9, ?_⟩
  rw [hk9 23 (by omega) (by omega), Function.update_of_ne (by omega),
    k7 23 (by omega) (by omega), e23]

lemma gblock_length (pc : ℕ) : (gblock pc).length = 39 := rfl
lemma skipB_length (pc : ℕ) : (skipB pc).length = 47 := by
  unfold skipB; rw [List.length_append, gblock_length]; rfl
lemma procBk_length (pc : ℕ) : (procBk pc).length = 46 := by
  unfold procBk; rw [List.length_append, gblock_length]; rfl
lemma addBk_length (pc : ℕ) : (addBk pc).length = 18 := rfl
lemma edgeBody_length (pc : ℕ) : (edgeBody pc).length = 213 := by
  unfold edgeBody
  simp only [List.length_append, skipB_length, procBk_length, addBk_length, List.length_cons,
    List.length_nil]

/-- The edge list `l` is stored in the input from cell `4 + n`. -/
structure Edges (G : Par) (l : List (ℕ × ℕ)) : Prop where
  hB : G.B = 4 + G.n + 2 * l.length
  inp : ∀ j (h : j < l.length),
    G.I0 (4 + G.n + 2 * j) = (l[j]).1 ∧ G.I0 (4 + G.n + 2 * j + 1) = (l[j]).2
  ok : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ G.n

lemma read_edge {G : Par} {l : List (ℕ × ℕ)} (hE : Edges G l) {H : List (ℕ × ℕ)}
    {Pt : ℕ → ℤ} {I : ℤ → ℤ} (h : OutOK G H Pt I) (j : ℕ) (hj : j < l.length) :
    I (4 + G.n + 2 * j) = (l[j]).1 ∧ I (4 + G.n + 2 * j + 1) = (l[j]).2 := by
  have hB := hE.hB
  rw [h.inp _ (by omega) (by omega), h.inp _ (by omega) (by omega)]
  exact hE.inp j hj

lemma edgeLoop_spec {l : List (ℕ × ℕ)} (hE : Edges G l) (hP : At P pc (edgeLoop pc))
    (suf : List (ℕ × ℕ)) :
    ∀ (done : List (ℕ × ℕ)), l = done ++ suf → ∀ (σ : AS) R Pt M I cur,
      Sim G σ R Pt M I → Pt 23 = 4 + G.n + 2 * done.length →
      To P t (216 * suf.length + 1) (mk pc R Pt M I cur)
        (LoopPost G (trun G.D G.Dh G.τ G.ε t (suf.flatMap edgeOps) cur σ) (pc + 216)
          (cur + 4 * suf.length)) := by
  unfold edgeLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (edgeBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  have hT : At P (pc + 214) [.padd 23 23 7, c_ (.pjle 0 0 pc)] :=
    hR.right (by rw [edgeBody_length])
  induction suf with
  | nil =>
    intro done hl σ R Pt M I cur hS h23
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    have hB := hE.hB
    rw [hl, List.append_nil] at hB
    rw [hS.con.p1, h23, hB]
  | cons p suf ih =>
    intro done hl σ R Pt M I cur hS h23
    have hlen : l.length = done.length + suf.length + 1 := by
      rw [hl, List.length_append, List.length_cons]; omega
    have hj : done.length < l.length := by omega
    have hp : l[done.length] = p := by
      simp only [hl]
      rw [List.getElem_append_right le_rfl]
      simp
    refine To.mono (k := (213 + (216 * suf.length + 1 + 1 + 1)) + 1)
      (i_pjle_f (hA 0 (by simp)) ?_ ?_) (by rw [List.length_cons]; omega)
    · have hB := hE.hB
      rw [hS.con.p1, h23, hB]; omega
    obtain ⟨ok1, ok2, ok3⟩ := hE.ok p (by rw [hl]; simp)
    obtain ⟨r1, r2⟩ := read_edge hE hS.out done.length hj
    rw [hp] at r1 r2
    refine (edgeBody_spec (cur := cur) hBd hS p.1 p.2 ok1 ok2 ok3 (by rw [h23]; exact r1)
      (by rw [h23]; exact r2)).trans (fun st h => ?_) le_rfl
    obtain ⟨R1, Pt1, M1, I1, rfl, hS1, h23'⟩ := h
    refine i_padd (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h23'' : Function.update Pt1 23 (Pt1 23 + Pt1 7) 23
        = 4 + (G.n : ℤ) + 2 * ((done ++ [p]).length : ℕ) := by
      rw [Function.update_self, h23', h23, hS1.con.p7, List.length_append,
        List.length_singleton]
      push_cast; ring
    have := ih (done ++ [p]) (by rw [hl]; simp) _ R1
      (Function.update Pt1 23 (Pt1 23 + Pt1 7)) M1 I1 (cur + 4)
      (hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)) h23''
    rw [show cur + 4 * (p :: suf).length = cur + 4 + 4 * suf.length by
      rw [List.length_cons]; omega, List.flatMap_cons, trun_append]
    exact this

end NodeStableProj.Dev.Prog
end

section
/-! The greedy fallback loop and the whole run of the program. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {pc cur : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {G : Par} {σ : AS}

structure GSim (G : Par) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (R : ℕ → ℝ) (Pt : ℕ → ℤ)
    (I : ℤ → ℤ) : Prop where
  con : Consts G R Pt
  deg : ∀ u : ℕ, 1 ≤ u → u ≤ G.n → I (-4 * (u : ℤ) + 3) = g.1 u
  out : OutOK G g.2 Pt I

lemma greedyBody_spec (hP : At P pc (greedyBody pc)) (g : (ℕ → ℕ) × List (ℕ × ℕ))
    (hS : GSim G g R Pt I) (u v : ℕ)
    (hu : 1 ≤ u) (huv : u < v) (hvn : v ≤ G.n)
    (hIu : I (Pt 23) = u) (hIv : I (Pt 23 + 1) = v) :
    To P t 21 (mk pc R Pt M I cur) (fun st => ∃ Pt' I',
      st = mk (pc + 21) R Pt' M I' cur ∧ GSim G (gstepG G.Dh g (u, v)) R Pt' I' ∧
      Pt' 23 = Pt 23) := by
  have hc := hS.con
  have hun : u ≤ G.n := by omega
  have hv : 1 ≤ v := by omega
  refine i_iload (hP 0 (by simp [greedyBody])) ?_
  refine i_padd (hP 1 (by simp [greedyBody])) ?_
  refine i_iload (hP 2 (by simp [greedyBody])) ?_
  refine i_pmul (hP 3 (by simp [greedyBody])) ?_
  refine i_psub (hP 4 (by simp [greedyBody])) ?_
  refine i_iload (hP 5 (by simp [greedyBody])) ?_
  refine i_pmul (hP 6 (by simp [greedyBody])) ?_
  refine i_psub (hP 7 (by simp [greedyBody])) ?_
  refine i_iload (hP 8 (by simp [greedyBody])) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hc.p6, hc.p8, hc.p9,
    hIu, hIv]
  have eu : (3 : ℤ) - 4 * (u : ℤ) = -4 * (u : ℤ) + 3 := by ring
  have ev : (3 : ℤ) - 4 * (v : ℤ) = -4 * (v : ℤ) + 3 := by ring
  rw [eu, ev, hS.deg u hu hun, hS.deg v hv hvn]
  generalize hPt1 : Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update Pt
    24 _) 28 _) 25 _) 21 _) 16 _) 20 _) 21 _) 17 _) 19 _ = Pt1
  have f1 : ∀ q, q ≠ 24 → q ≠ 28 → q ≠ 25 → q ≠ 21 → q ≠ 16 → q ≠ 20 → q ≠ 17 → q ≠ 19 →
      Pt1 q = Pt q := by
    intro q a1 a2 a3 a4 a5 a6 a7 a8
    rw [← hPt1]
    simp only [Function.update_apply, if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5,
      if_neg a6, if_neg a7, if_neg a8]
  have F : ∀ q, q ≤ 15 ∨ q = 22 ∨ q = 23 ∨ q = 26 ∨ q = 27 ∨ q = 29 → Pt1 q = Pt q := by
    intro q hq
    exact f1 q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have e24 : Pt1 24 = u := by rw [← hPt1]; simp [Function.update_apply]
  have e25 : Pt1 25 = v := by rw [← hPt1]; simp [Function.update_apply]
  have e20 : Pt1 20 = g.1 u := by rw [← hPt1]; simp [Function.update_apply]
  have e19 : Pt1 19 = g.1 v := by rw [← hPt1]; simp [Function.update_apply]
  have e16 : Pt1 16 = -4 * (u : ℤ) + 3 := by rw [← hPt1]; simp [Function.update_apply]
  have e17 : Pt1 17 = -4 * (v : ℤ) + 3 := by rw [← hPt1]; simp [Function.update_apply]
  have e3 : Pt1 3 = G.Dh := by rw [F 3 (by omega)]; exact hc.p3
  have no : ∀ pcc : ℕ, pcc = pc + 21 → ¬ (g.1 u < G.Dh ∧ g.1 v < G.Dh) →
      ∃ Pt' I', mk pcc R Pt1 M I cur = mk (pc + 21) R Pt' M I' cur ∧
        GSim G (gstepG G.Dh g (u, v)) R Pt' I' ∧ Pt' 23 = Pt 23 := by
    intro pcc e h
    subst e
    refine ⟨_, _, rfl, ?_, F 23 (by omega)⟩
    have : gstepG G.Dh g (u, v) = g := if_neg h
    rw [this]
    exact ⟨hc.congr (fun _ _ => rfl) (fun r hr => F r (by omega)), hS.deg,
      hS.out.congr (F 26 (by omega)) (F 27 (by omega)) (fun _ _ => rfl)⟩
  by_cases h1 : G.Dh ≤ g.1 u
  · refine i_pjle_t (hP 9 (by simp [greedyBody])) ?_ (To.done (no _ rfl (by omega)))
    rw [e3, e20]; exact_mod_cast h1
  refine i_pjle_f (hP 9 (by simp [greedyBody])) ?_ ?_
  · rw [e3, e20]; exact_mod_cast h1
  by_cases h2 : G.Dh ≤ g.1 v
  · refine i_pjle_t (hP 10 (by simp [greedyBody])) ?_ (To.done (no _ rfl (by omega)))
    rw [e3, e19]; exact_mod_cast h2
  refine i_pjle_f (hP 10 (by simp [greedyBody])) ?_ ?_
  · rw [e3, e19]; exact_mod_cast h2
  have p26 : Pt1 26 = Pt 26 := F 26 (by omega)
  have p27 : Pt1 27 = Pt 27 := F 27 (by omega)
  have p7 : Pt1 7 = 2 := by rw [F 7 (by omega)]; exact hc.p7
  have p6 : Pt1 6 = 1 := by rw [F 6 (by omega)]; exact hc.p6
  have p1 : Pt1 1 = G.B := by rw [F 1 (by omega)]; exact hc.p1
  refine i_istore (hP 11 (by simp [greedyBody])) ?_
  refine i_padd (hP 12 (by simp [greedyBody])) ?_
  refine i_istore (hP 13 (by simp [greedyBody])) ?_
  refine i_padd (hP 14 (by simp [greedyBody])) ?_
  refine i_pinc (hP 15 (by simp [greedyBody])) ?_
  refine i_istore (hP 16 (by simp [greedyBody])) ?_
  refine i_pinc (hP 17 (by simp [greedyBody])) ?_
  refine i_istore (hP 18 (by simp [greedyBody])) ?_
  refine i_pinc (hP 19 (by simp [greedyBody])) ?_
  refine i_istore (hP 20 (by simp [greedyBody])) (To.done ?_)
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, e24, e25, e20, e19,
    e16, e17, p26, p27, p7, p6, p1]
  refine ⟨_, _, rfl, ?_, ?_⟩
  swap
  · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false]
    exact F 23 (by omega)
  have hg : gstepG G.Dh g (u, v) = (Function.update (Function.update g.1 u (g.1 u + 1)) v
      (g.1 v + 1), g.2 ++ [(u, v)]) := if_pos (by simp only; omega)
  rw [hg]
  refine ⟨hc.congr (fun _ _ => rfl) (fun r hr => ?_), ?_, ?_⟩
  · simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact F r (by omega)
  · intro w hw hwn
    show _ = ((Function.update (Function.update g.1 u (g.1 u + 1)) v (g.1 v + 1) w : ℕ) : ℤ)
    by_cases hwv : w = v
    · subst hwv; rw [Function.update_self, Function.update_self]; simp
    rw [Function.update_of_ne (show -4 * (w : ℤ) + 3 ≠ -4 * (v : ℤ) + 3 by omega),
      Function.update_of_ne hwv]
    by_cases hwu : w = u
    · subst hwu; rw [Function.update_self, Function.update_self]; simp
    rw [Function.update_of_ne (show -4 * (w : ℤ) + 3 ≠ -4 * (u : ℤ) + 3 by omega),
      Function.update_of_ne hwu, append_cells hS.out _ _ _ _ (by omega)]
    exact hS.deg w hw hwn
  · have hout : OutOK G (g.2 ++ [(u, v)]) (Function.update (Function.update (Function.update
        (Function.update (Function.update Pt1 28 (Pt 26 + 1)) 26 (Pt 26 + 2)) 27 (Pt 27 + 1))
          20 ((g.1 u : ℤ) + 1)) 19 ((g.1 v : ℤ) + 1))
        (Function.update (Function.update (Function.update I (Pt 26) (u : ℤ)) (Pt 26 + 1)
          (v : ℤ)) G.B (Pt 27 + 1)) :=
      outOK_append hS.out u v (by simp [Function.update_apply]) (by simp [Function.update_apply])
    refine hout.congr rfl rfl (fun z hz => ?_)
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

def GPost (G : Par) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (pc' cur' : ℕ) (st : State) : Prop :=
  ∃ R' Pt' M' I', st = mk pc' R' Pt' M' I' cur' ∧ GSim G g R' Pt' I'

lemma greedyLoop_spec {l : List (ℕ × ℕ)} (hE : Edges G l) (hP : At P pc (greedyLoop pc))
    (suf : List (ℕ × ℕ)) :
    ∀ (done : List (ℕ × ℕ)), l = done ++ suf → ∀ g R Pt (M : ℤ → ℝ) I cur,
      GSim G g R Pt I → Pt 23 = 4 + G.n + 2 * done.length →
      To P t (24 * suf.length + 1) (mk pc R Pt M I cur)
        (GPost G (suf.foldl (gstepG G.Dh) g) (pc + 24) cur) := by
  unfold greedyLoop at hP
  have hA := hP.left
  have hR : At P (pc + 1) (greedyBody (pc + 1) ++ [.padd 23 23 7, c_ (.pjle 0 0 pc)]) :=
    hP.right rfl
  have hBd := hR.left
  have hT : At P (pc + 22) [.padd 23 23 7, c_ (.pjle 0 0 pc)] := hR.right rfl
  induction suf with
  | nil =>
    intro done hl g R Pt M I cur hS h23
    refine i_pjle_t (hA 0 (by simp)) ?_ (To.done ⟨_, _, _, _, rfl, hS⟩)
    have hB := hE.hB
    rw [hl, List.append_nil] at hB
    rw [hS.con.p1, h23, hB]
  | cons p suf ih =>
    intro done hl g R Pt M I cur hS h23
    have hlen : l.length = done.length + suf.length + 1 := by
      rw [hl, List.length_append, List.length_cons]; omega
    have hj : done.length < l.length := by omega
    have hp : l[done.length] = p := by
      simp only [hl]
      rw [List.getElem_append_right le_rfl]
      simp
    refine To.mono (k := (21 + (24 * suf.length + 1 + 1 + 1)) + 1)
      (i_pjle_f (hA 0 (by simp)) ?_ ?_) (by rw [List.length_cons]; omega)
    · have hB := hE.hB
      rw [hS.con.p1, h23, hB]; omega
    obtain ⟨ok1, ok2, ok3⟩ := hE.ok p (by rw [hl]; simp)
    obtain ⟨r1, r2⟩ := read_edge hE hS.out done.length hj
    rw [hp] at r1 r2
    refine (greedyBody_spec (cur := cur) (M := M) hBd g hS p.1 p.2 ok1 ok2 ok3
      (by rw [h23]; exact r1) (by rw [h23]; exact r2)).trans (fun st h => ?_) le_rfl
    obtain ⟨Pt1, I1, rfl, hS1, h23'⟩ := h
    refine i_padd (hT 0 (by simp)) ?_
    refine i_pjle_t (hT 1 (by simp)) le_rfl ?_
    have h23'' : Function.update Pt1 23 (Pt1 23 + Pt1 7) 23
        = 4 + (G.n : ℤ) + 2 * ((done ++ [p]).length : ℕ) := by
      rw [Function.update_self, h23', h23, hS1.con.p7, List.length_append,
        List.length_singleton]
      push_cast; ring
    have hS2 : GSim G (gstepG G.Dh g p) R (Function.update Pt1 23 (Pt1 23 + Pt1 7)) I1 :=
      ⟨hS1.con.congr (fun _ _ => rfl) (fun r hr => Function.update_of_ne (by omega) _ _),
        hS1.deg, hS1.out.congr (Function.update_of_ne (by omega) _ _)
          (Function.update_of_ne (by omega) _ _) (fun _ _ => rfl)⟩
    exact ih (done ++ [p]) (by rw [hl]; simp) _ R _ M I1 cur hS2 h23''

/-! ### The whole program -/

lemma i_halt (h : P[pc]? = some Instr.halt) {Q : State → Prop} {k : ℕ}
    (H : Q ⟨⟨pc + 1, R, Pt, M⟩, I, cur, true⟩) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  To.step1 (s' := ⟨⟨pc + 1, R, Pt, M⟩, I, cur, true⟩) (by simp [step, h]) (To.done H)

lemma decode_of {G : Par} {H : List (ℕ × ℕ)} {Pt : ℕ → ℤ} {I : ℤ → ℤ}
    (h : OutOK G H Pt I) : decodeEdges I G.B = toE H := by
  unfold decodeEdges toE
  congr 1
  rw [h.len, Int.toNat_natCast]
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map]
  refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
  simp only [List.length_map, List.length_range] at h1
  obtain ⟨a, b⟩ := h.out i h1
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, a, b, Int.toNat_natCast]

lemma at_self (P : Program) : At P 0 P := fun i h => by
  rw [Nat.zero_add]; exact List.getElem?_eq_getElem h

lemma prologue_length : prologue.length = 24 := rfl
lemma etaLoop_length (pc : ℕ) : (etaLoop pc).length = 20 := rfl
lemma edgeLoop_length (pc : ℕ) : (edgeLoop pc).length = 216 := by
  unfold edgeLoop
  simp only [List.length_append, edgeBody_length, List.length_cons, List.length_nil]
lemma finLoop_length (pc : ℕ) : (finLoop pc).length = 52 := by
  unfold finLoop finBody
  simp only [List.length_append, skipB_length, List.length_cons, List.length_nil]
lemma greedyLoop_length (pc : ℕ) : (greedyLoop pc).length = 24 := rfl

lemma prog_parts :
    At prog 0 prologue ∧ At prog 24 (etaLoop 24) ∧ At prog 44 [.padd 23 8 4] ∧
    At prog 45 (edgeLoop 45) ∧ At prog 261 [c_ (.pset 22 1)] ∧ At prog 262 (finLoop 262) ∧
    At prog 314 [c_ (.pjle 14 0 343), c_ (.pset 27 0), .istore 1 27, .padd 26 1 6,
      .padd 23 8 4] ∧ At prog 319 (greedyLoop 319) ∧ At prog 343 [.halt] := by
  have h0 : At prog 0 prog := at_self _
  have e : prog = prologue ++ (etaLoop 24 ++ ([.padd 23 8 4] ++ (edgeLoop 45 ++
      ([c_ (.pset 22 1)] ++ (finLoop 262 ++ ([c_ (.pjle 14 0 343), c_ (.pset 27 0),
      .istore 1 27, .padd 26 1 6, .padd 23 8 4] ++ (greedyLoop 319 ++ [.halt]))))))) := rfl
  rw [e] at h0
  rw [e]
  have a1 := h0.left
  have b1 := h0.right (pc' := 24) (by rw [prologue_length])
  have a2 := b1.left
  have b2 := b1.right (pc' := 44) (by rw [etaLoop_length])
  have a3 := b2.left
  have b3 := b2.right (pc' := 45) (by rw [List.length_singleton])
  have a4 := b3.left
  have b4 := b3.right (pc' := 261) (by rw [edgeLoop_length])
  have a5 := b4.left
  have b5 := b4.right (pc' := 262) (by rw [List.length_singleton])
  have a6 := b5.left
  have b6 := b5.right (pc' := 314) (by rw [finLoop_length])
  have a7 := b6.left
  have b7 := b6.right (pc' := 319) (by simp only [List.length_cons, List.length_nil])
  have a8 := b7.left
  have b8 := b7.right (pc' := 343) (by rw [greedyLoop_length])
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, b8⟩

/-! ### The initial state -/

def cells (D Dh n : ℕ) (vs : List ℕ) (l : List (ℕ × ℕ)) : List ℤ :=
  [(D : ℤ), (Dh : ℤ)] ++ ([(n : ℤ), (l.length : ℤ)] ++ (vs.map (fun v => (v : ℤ)) ++
    l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]))

def I0f (L : List ℤ) : ℤ → ℤ := fun z => if 0 ≤ z then L.getD z.toNat 0 else 0

noncomputable def M0f (ε : ℝ) : ℤ → ℝ := fun z => if 0 ≤ z then [ε].getD z.toNat 0 else 0

lemma init_eq (D Dh : ℕ) (ε : ℝ) (vs : List ℕ) (l : List (ℕ × ℕ)) :
    projectionInit D Dh ε vs l
      = mk 0 (fun _ => 0) (fun _ => 0) (M0f ε) (I0f (cells D Dh vs.length vs l)) 0 := by
  unfold projectionInit initState graphCells cells I0f M0f
  simp only [List.append_assoc]

lemma flat_get (l : List (ℕ × ℕ)) : ∀ j (h : j < l.length),
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD (2 * j) 0 = (l[j]).1 ∧
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD (2 * j + 1) 0 = (l[j]).2 := by
  induction l with
  | nil => intro j h; simp at h
  | cons p l ih =>
    intro j h
    cases j with
    | zero => simp
    | succ j =>
      have := ih j (by simpa using h)
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      simpa [List.flatMap_cons] using this

lemma flat_length (l : List (ℕ × ℕ)) :
    (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [List.flatMap_cons, ih]; ring

noncomputable def mkPar (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ) (l : List (ℕ × ℕ)) : Par :=
  { n := n, D := D, Dh := Dh, ε := ε, τ := ((D : ℝ) + Dh) / 2,
    B := 4 + n + 2 * l.length, hB := by omega, I0 := I0f (cells D Dh n vs l) }

lemma cells_tail (D Dh n : ℕ) (vs : List ℕ) (l : List (ℕ × ℕ)) (hvs : vs.length = n) (k : ℕ) :
    (cells D Dh n vs l).getD (4 + n + k) 0
      = (l.flatMap fun p => [(p.1 : ℤ), (p.2 : ℤ)]).getD k 0 := by
  unfold cells
  rw [← List.append_assoc, ← List.append_assoc, List.getD_append_right]
  · congr 1; simp [hvs]; omega
  · simp [hvs]; omega

lemma mkEdges (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ) (l : List (ℕ × ℕ)) (hvs : vs.length = n)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) : Edges (mkPar D Dh n ε vs l) l := by
  refine ⟨rfl, fun j hj => ?_, hl⟩
  show I0f _ (4 + (n : ℤ) + 2 * j) = _ ∧ I0f _ (4 + (n : ℤ) + 2 * j + 1) = _
  unfold I0f
  rw [if_pos (by omega), if_pos (by omega),
    show (4 + (n : ℤ) + 2 * j).toNat = 4 + n + 2 * j by omega,
    show (4 + (n : ℤ) + 2 * j + 1).toNat = 4 + n + (2 * j + 1) by omega,
    cells_tail D Dh n vs l hvs, cells_tail D Dh n vs l hvs]
  exact flat_get l j hj

lemma prologue_spec (hP : At P 0 prologue) (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ)
    (l : List (ℕ × ℕ)) (hvs : vs.length = n) :
    To P t 24 (mk 0 (fun _ => 0) (fun _ => 0) (M0f ε) (I0f (cells D Dh n vs l)) 0)
      (fun st => ∃ R Pt, st = mk 24 R Pt (M0f ε) (I0f (cells D Dh n vs l)) 0 ∧
        Sim (mkPar D Dh n ε vs l) AS.init R Pt (M0f ε) (I0f (cells D Dh n vs l)) ∧
        Pt 22 = 1) := by
  have c0 : I0f (cells D Dh n vs l) 0 = D := by simp [I0f, cells]
  have c1 : I0f (cells D Dh n vs l) 1 = Dh := by simp [I0f, cells]
  have c2 : I0f (cells D Dh n vs l) 2 = n := by simp [I0f, cells]
  have c3 : I0f (cells D Dh n vs l) 3 = l.length := by simp [I0f, cells]
  have m0 : M0f ε 0 = ε := by simp [M0f]
  refine i_pset (hP 0 (by simp [prologue])) ?_
  refine i_pset (hP 1 (by simp [prologue])) ?_
  refine i_pset (hP 2 (by simp [prologue])) ?_
  refine i_pset (hP 3 (by simp [prologue])) ?_
  refine i_iload (hP 4 (by simp [prologue])) ?_
  refine i_iload (hP 5 (by simp [prologue])) ?_
  refine i_iload (hP 6 (by simp [prologue])) ?_
  refine i_iload (hP 7 (by simp [prologue])) ?_
  refine i_load (hP 8 (by simp [prologue])) ?_
  refine i_const (hP 9 (by simp [prologue])) ?_
  refine i_const (hP 10 (by simp [prologue])) ?_
  refine i_padd (hP 11 (by simp [prologue])) ?_
  refine i_toReal (hP 12 (by simp [prologue])) ?_
  refine i_mul (hP 13 (by simp [prologue])) ?_
  refine i_const (hP 14 (by simp [prologue])) ?_
  refine i_div (hP 15 (by simp [prologue])) ?_
  refine i_const (hP 16 (by simp [prologue])) ?_
  refine i_div (hP 17 (by simp [prologue])) ?_
  refine i_padd (hP 18 (by simp [prologue])) ?_
  refine i_padd (hP 19 (by simp [prologue])) ?_
  refine i_padd (hP 20 (by simp [prologue])) ?_
  refine i_padd (hP 21 (by simp [prologue])) ?_
  refine i_padd (hP 22 (by simp [prologue])) ?_
  refine i_pset (hP 23 (by simp [prologue])) (To.done ?_)
  refine ⟨_, _, rfl, ?_, ?_⟩
  swap
  · simp [Function.update_apply]
  have hB : (4 : ℤ) + n + l.length + l.length = 4 + n + 2 * l.length := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;>
      simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, c0, c1, c2, c3, m0,
        mkPar]
    · push_cast; ring
    · exact hB
  · simp [Function.update_apply, AS.init]
  · simp [Function.update_apply, AS.init]
  · intro u hu _
    show M0f ε u = 0
    unfold M0f
    rw [if_pos (by omega), Int.toNat_natCast, List.getD_eq_default _ _ (by simpa using hu)]
  · intro u hu _
    show I0f _ _ = ((0 : ℕ) : ℤ)
    unfold I0f; rw [if_neg (by omega)]; rfl
  · intro u hu _
    show I0f _ _ = (if false = true then 1 else 0)
    unfold I0f; rw [if_neg (by omega)]; rfl
  · intro u hu _
    show I0f _ _ = ((0 : ℕ) : ℤ)
    unfold I0f; rw [if_neg (by omega)]; rfl
  · intro u hu _
    unfold I0f; rw [if_neg (by omega)]
  · have hI : I0f (cells D Dh n vs l) (4 + n + 2 * l.length) = 0 := by
      unfold I0f
      rw [if_pos (by omega),
        show (4 + (n : ℤ) + 2 * l.length).toNat = 4 + n + 2 * l.length by omega,
        cells_tail D Dh n vs l hvs, List.getD_eq_default _ _ (by rw [flat_length])]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, c0, c1, c2, c3,
        mkPar, AS.init, List.length_nil]
      push_cast; ring
    · simp [Function.update_apply, AS.init]
    · exact hI
    · intro i hi; simp [AS.init] at hi
    · intro z _ _; rfl

lemma flatMap_edgeOps_length (l : List (ℕ × ℕ)) :
    (l.flatMap edgeOps).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [List.flatMap_cons, ih, edgeOps]; ring

/-- The program halts on every tape within a linear number of steps, with the output of the
abstract algorithm. -/
theorem run_prog (D Dh n : ℕ) (ε : ℝ) (vs : List ℕ) (l : List (ℕ × ℕ)) (hvs : vs.length = n)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) (t : ℕ → unitInterval) :
    To prog t (72 * n + 240 * l.length + 40) (projectionInit D Dh ε vs l)
      (fun st => st.halted = true ∧ decodeProjection st =
        outE Dh l (trun D Dh (((D : ℝ) + Dh) / 2) ε t (aops n l) 0 AS.init)) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := prog_parts
  set G := mkPar D Dh n ε vs l with hG
  have hE : Edges G l := mkEdges D Dh n ε vs l hvs hl
  have gn : G.n = n := rfl
  have gD : G.D = D := rfl
  have gDh : G.Dh = Dh := rfl
  have gτ : G.τ = ((D : ℝ) + Dh) / 2 := rfl
  have gε : G.ε = ε := rfl
  rw [init_eq, hvs]
  set σ1 := trun D Dh (((D : ℝ) + Dh) / 2) ε t ((List.range' 1 n).map AOp.eta) 0 AS.init with h1
  set σ2 := trun D Dh (((D : ℝ) + Dh) / 2) ε t (l.flatMap edgeOps) n σ1 with h2
  set σ3 := trun D Dh (((D : ℝ) + Dh) / 2) ε t
    ((List.range' 1 n).map fun u => AOp.skip u n) (n + 4 * l.length) σ2 with h3
  have hall : trun D Dh (((D : ℝ) + Dh) / 2) ε t (aops n l) 0 AS.init = σ3 := by
    have hlen := flatMap_edgeOps_length l
    unfold aops
    rw [trun_append, trun_append, h3, h2, h1]
    simp only [List.length_map, List.length_range', hlen, Nat.zero_add]
  rw [hall]
  refine (prologue_spec p1 D Dh n ε vs l hvs).trans
    (k2 := 72 * n + 240 * l.length + 16) (fun st h => ?_) (by omega)
  obtain ⟨R, Pt, rfl, hS, h22⟩ := h
  refine (etaLoop_spec p2 n 1 le_rfl (by rw [gn]; omega) _ R Pt _ _ 0 hS h22).trans
    (k2 := 52 * n + 240 * l.length + 15) (fun st h => ?_) (by omega)
  obtain ⟨R1, Pt1, M1, I1, rfl, hS1⟩ := h
  rw [Nat.zero_add]
  rw [gD, gDh, gτ, gε, ← h1] at hS1
  refine To.mono (k := (52 * n + 240 * l.length + 14) + 1) ?_ le_rfl
  refine i_padd (p3 0 (by simp)) ?_
  have hS1' : Sim G σ1 R1 (Function.update Pt1 23 (Pt1 8 + Pt1 4)) M1 I1 :=
    hS1.ptr (fun r hr => Function.update_of_ne (by omega) _ _)
  have h23 : Function.update Pt1 23 (Pt1 8 + Pt1 4) 23
      = 4 + G.n + 2 * ([] : List (ℕ × ℕ)).length := by
    rw [Function.update_self, hS1.con.p8, hS1.con.p4]; simp [hG]
  refine (edgeLoop_spec hE p4 l [] rfl _ R1 _ M1 I1 n hS1' h23).trans
    (k2 := 52 * n + 24 * l.length + 13) (fun st h => ?_) (by omega)
  obtain ⟨R2, Pt2, M2, I2, rfl, hS2⟩ := h
  rw [gD, gDh, gτ, gε, ← h2] at hS2
  refine To.mono (k := (52 * n + 24 * l.length + 12) + 1) ?_ le_rfl
  refine i_pset (p5 0 (by simp)) ?_
  have hS2' : Sim G σ2 R2 (Function.update Pt2 22 1) M2 I2 :=
    hS2.ptr (fun r hr => Function.update_of_ne (by omega) _ _)
  refine (finLoop_spec p6 n 1 le_rfl (by rw [gn]; omega) _ R2 _ M2 I2 (n + 4 * l.length) hS2'
    (by simp)).trans (k2 := 24 * l.length + 11) (fun st h => ?_) (by omega)
  obtain ⟨R3, Pt3, M3, I3, rfl, hS3⟩ := h
  rw [gD, gDh, gτ, gε, gn, ← h3] at hS3
  have fin : ∀ (R : ℕ → ℝ) (Pt : ℕ → ℤ) (M : ℤ → ℝ) (I : ℤ → ℤ) (cur : ℕ)
      (H : List (ℕ × ℕ)), Consts G R Pt → OutOK G H Pt I → toE H = outE Dh l σ3 →
      To prog t 1 (mk 343 R Pt M I cur)
        (fun st => st.halted = true ∧ decodeProjection st = outE Dh l σ3) := by
    intro R Pt M I cur H hc ho he
    refine i_halt (p9 0 (by simp)) ⟨rfl, ?_⟩
    show decodeEdges I (Pt 1) = _
    rw [hc.p1, decode_of ho, he]
  by_cases hbad : σ3.bad = true
  swap
  · have hb : σ3.bad = false := by simpa using hbad
    refine To.mono (k := 1 + 1) ?_ (by omega)
    refine i_pjle_t (p7 0 (by simp)) ?_ ?_
    · rw [hS3.p14, hS3.con.p0, hb]; simp
    exact fin _ _ _ _ _ σ3.H hS3.con hS3.out (by unfold outE; rw [if_neg hbad])
  refine To.mono (k := (24 * l.length + 1 + 1) + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
  refine i_pjle_f (p7 0 (by simp)) ?_ ?_
  · rw [hS3.p14, hS3.con.p0, if_pos hbad]; omega
  refine i_pset (p7 1 (by simp)) ?_
  refine i_istore (p7 2 (by simp)) ?_
  refine i_padd (p7 3 (by simp)) ?_
  refine i_padd (p7 4 (by simp)) ?_
  simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, hS3.con.p1,
    hS3.con.p4, hS3.con.p6, hS3.con.p8]
  generalize hPt4 : Function.update (Function.update (Function.update Pt3 27 0) 26 (G.B + 1))
    23 (4 + (G.n : ℤ)) = Pt4
  have f4 : ∀ q, q ≠ 27 → q ≠ 26 → q ≠ 23 → Pt4 q = Pt3 q := by
    intro q a b c
    rw [← hPt4, Function.update_of_ne c, Function.update_of_ne b, Function.update_of_ne a]
  have hg : GSim G (fun _ => 0, []) R3 Pt4 (Function.update I3 G.B 0) := by
    refine ⟨hS3.con.congr (fun _ _ => rfl) (fun r hr => f4 r (by omega) (by omega) (by omega)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu hun
      have := G.hB
      rw [Function.update_of_ne (by omega)]
      exact hS3.md u hu hun
    · rw [← hPt4]; simp [Function.update_apply]
    · rw [← hPt4]; simp [Function.update_apply]
    · simp
    · intro i hi; simp at hi
    · intro z hz hzB
      rw [Function.update_of_ne (by omega)]
      exact hS3.out.inp z hz hzB
  refine (greedyLoop_spec hE p8 l [] rfl _ R3 Pt4 M3 _ _ hg
    (by rw [← hPt4]; simp)).trans (k2 := 1) (fun st h => ?_) le_rfl
  obtain ⟨R5, Pt5, M5, I5, rfl, hS5⟩ := h
  refine fin _ _ _ _ _ _ hS5.con hS5.out ?_
  unfold outE greedy
  rw [if_pos hbad]
  rfl

end NodeStableProj.Dev.Prog
end

section
/-! The output law: the tape-driven abstract algorithm against Algorithm 5. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main PrivLearn.Generic

/-! ### The probability of a raised flag -/

lemma lap_p0 (τ ε η : ℝ) (hε : 0 < ε) (c : ℝ) :
    laplace (4 / ε) {x | τ + η < c + x} = ENNReal.ofReal
      (if 0 ≤ τ + η - c then Real.exp (-((τ + η - c) * (ε / 4))) / 2
       else 1 - Real.exp ((τ + η - c) * (ε / 4)) / 2) := by
  have hb : 0 < 4 / ε := by positivity
  have := NodeStableProj.Dev.Lap.lap_prob _ hb
  have : NullSingletonClass (laplace (4 / ε)) := by unfold laplace; infer_instance
  have hs : {x : ℝ | τ + η < c + x} = Ioi (τ + η - c) := by
    ext x; simp only [Set.mem_ofPred_eq, mem_Ioi]; constructor <;> intro <;> linarith
  rw [hs]
  generalize τ + η - c = s
  split_ifs with h
  · rw [measure_congr Ioi_ae_eq_Ici, NodeStableProj.Dev.Lap.lap_Ici _ _ hb h]
    congr 2; congr 1; field_simp
  · have h1 := NodeStableProj.Dev.Lap.lap_Iic (4 / ε) (-s) hb (by linarith)
    rw [neg_neg] at h1
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, h1,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    congr 3; congr 1; field_simp

lemma p0val_mem (τ ε η : ℝ) (hε : 0 < ε) (c : ℕ) : 0 < p0val τ ε η c ∧ p0val τ ε η c < 1 := by
  unfold p0val
  split_ifs with h
  · have h1 : Real.exp (-((τ + η - c) * (ε / 4))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (τ + η - c) * (ε / 4) := mul_nonneg h (by positivity)
      linarith
    have := Real.exp_pos (-((τ + η - c) * (ε / 4)))
    constructor <;> linarith
  · have h1 : Real.exp ((τ + η - c) * (ε / 4)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
    have := Real.exp_pos ((τ + η - c) * (ε / 4))
    constructor <;> linarith

lemma qval_eq (p : ℝ) (hp : p < 1) (L : ℕ) : qval p L = 1 - (1 - p) ^ L := by
  unfold qval
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]

lemma geom_le (p U : ℝ) (L : ℕ) :
    geomOfUniform p U ≤ L ↔
      (∃ j, j ≤ L ∧ (1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j)) ∨ ∀ j, ¬ (1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j) := by
  unfold geomOfUniform
  set s : Set ℕ := {j : ℕ | 1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j} with hs
  have hmem : ∀ j, j ∈ s ↔ (1 ≤ j ∧ U ≤ 1 - (1 - p) ^ j) := fun j => Iff.rfl
  simp only [← hmem]
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  constructor
  · intro hl
    exact Or.inl ⟨sInf s, hl, Nat.sInf_mem h⟩
  · rintro (⟨j, hj, hjs⟩ | h2)
    · exact (Nat.sInf_le hjs).trans hj
    · obtain ⟨j, hj⟩ := h
      exact absurd hj (h2 j)

lemma meas_geom {α : Type*} [MeasurableSpace α] {p U : α → ℝ} (hp : Measurable p)
    (hU : Measurable U) {L : α → ℕ} (hL : Measurable L) :
    MeasurableSet {x | geomOfUniform (p x) (U x) ≤ L x} := by
  simp only [geom_le]
  have h : ∀ j : ℕ, MeasurableSet {x | 1 ≤ j ∧ U x ≤ 1 - (1 - p x) ^ j} := fun j =>
    (MeasurableSet.const _).inter
      (measurableSet_le hU (measurable_const.sub ((measurable_const.sub hp).pow_const j)))
  have hj : ∀ j : ℕ, MeasurableSet {x | j ≤ L x} := fun j =>
    hL (MeasurableSet.of_discrete (s := {n | j ≤ n}))
  refine measurableSet_setOf.2 (Measurable.or ?_ ?_)
  · exact Measurable.exists fun j =>
      Measurable.and (measurableSet_setOf.1 (hj j)) (measurableSet_setOf.1 (h j))
  · exact Measurable.forall fun j => (measurableSet_setOf.1 (h j)).not

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

lemma unif_geom (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (L : ℕ) (hL : 1 ≤ L) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) {U | geomOfUniform p U ≤ L} =
      ENNReal.ofReal (1 - (1 - p) ^ L) := by
  set q := 1 - (1 - p) ^ L with hq
  have hr0 : 0 ≤ 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hq1 : q ≤ 1 := by
    have := pow_nonneg hr0 L
    linarith
  have hae : {U : ℝ | geomOfUniform p U ≤ L} =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Set.Iic q := by
    have h1 : ∀ᵐ U ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), U ≠ 1 :=
      ae_restrict_of_ae (by
        rw [ae_iff]
        simp)
    have h2 : ∀ᵐ U ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), U ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [h1, h2] with U hU1 hU
    have hU' : U < 1 := lt_of_le_of_ne hU.2 hU1
    refine propext ?_
    show geomOfUniform p U ≤ L ↔ U ≤ q
    rw [geom_le]
    constructor
    · rintro (⟨j, hj, _, h⟩ | h)
      · have : (1 - p) ^ L ≤ (1 - p) ^ j := pow_le_pow_of_le_one hr0 hr1.le hj
        linarith
      · exfalso
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - U by linarith) hr1
        refine h (n + 1) ⟨by omega, ?_⟩
        have : (1 - p) ^ (n + 1) ≤ (1 - p) ^ n :=
          pow_le_pow_of_le_one hr0 hr1.le (by omega)
        linarith
    · intro h
      exact Or.inl ⟨L, le_rfl, hL, h⟩
  rw [measure_congr hae, Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 q := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hq1⟩
  rw [this, Real.volume_Icc, sub_zero]

lemma measurable_lapInv (b : ℝ) : Measurable (fun u : unitInterval => lapInv b u) := by
  unfold lapInv
  refine Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) ?_ ?_
  · exact (Real.measurable_log.comp (measurable_subtype_coe.const_mul 2)).const_mul b
  · exact ((Real.measurable_log.comp
      ((measurable_subtype_coe.const_sub 1).const_mul 2)).const_mul b).neg

lemma lap_cdf (b t : ℝ) (hb : 0 < b) :
    laplace b (Iic t) = ENNReal.ofReal
      (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) := by
  have := NodeStableProj.Dev.Lap.lap_prob b hb
  split_ifs with h
  · have h1 := NodeStableProj.Dev.Lap.lap_Iic b (-t) hb (by linarith)
    simpa using h1
  · have ht : 0 ≤ t := not_lt.1 h
    have h1 : laplace b (Ioi t) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
      have : NullSingletonClass (laplace b) := by unfold laplace; infer_instance
      rw [measure_congr Ioi_ae_eq_Ici]
      exact NodeStableProj.Dev.Lap.lap_Ici b t hb ht
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, h1,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]

lemma lapInv_le_iff (b t u : ℝ) (hb : 0 < b) (h0 : 0 < u) (h1 : u < 1) :
    lapInv b u ≤ t ↔
      u ≤ (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) := by
  have key1 : u < 1 / 2 → (lapInv b u ≤ t ↔ u ≤ Real.exp (t / b) / 2) := by
    intro h
    have e : b * Real.log (2 * u) ≤ t ↔ Real.log (2 * u) ≤ t / b := by
      rw [le_div_iff₀ hb, mul_comm]
    rw [lapInv, if_pos h, e, Real.log_le_iff_le_exp (by linarith)]
    constructor <;> intro <;> linarith
  have key2 : ¬ u < 1 / 2 → (lapInv b u ≤ t ↔ u ≤ 1 - Real.exp (-t / b) / 2) := by
    intro h
    have e : -(b * Real.log (2 * (1 - u))) ≤ t ↔ -t / b ≤ Real.log (2 * (1 - u)) := by
      rw [div_le_iff₀ hb]
      constructor <;> intro <;> nlinarith
    rw [lapInv, if_neg h, e, Real.le_log_iff_exp_le (by linarith)]
    constructor <;> intro <;> linarith
  split_ifs with ht
  · have he : Real.exp (t / b) < 1 := by
      rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos ht hb
    by_cases h : u < 1 / 2
    · exact key1 h
    · rw [key2 h]
      have : 1 < Real.exp (-t / b) := by
        rw [Real.one_lt_exp_iff]; exact div_pos (by linarith) hb
      constructor <;> intro <;> linarith [not_lt.1 h]
  · have he : Real.exp (-t / b) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 ht]) hb.le
    by_cases h : u < 1 / 2
    · rw [key1 h]
      have : 1 ≤ Real.exp (t / b) := by
        rw [Real.one_le_exp_iff]; exact div_nonneg (not_lt.1 ht) hb.le
      constructor <;> intro <;> linarith
    · exact key2 h

lemma map_lapInv (b : ℝ) (hb : 0 < b) :
    (volume : Measure unitInterval).map (fun u : unitInterval => lapInv b u) = laplace b := by
  have := NodeStableProj.Dev.Lap.lap_prob b hb
  have hp : IsProbabilityMeasure
      ((volume : Measure unitInterval).map (fun u : unitInterval => lapInv b u)) :=
    Measure.isProbabilityMeasure_map (measurable_lapInv b).aemeasurable
  refine Measure.ext_of_Iic _ _ (fun t => ?_)
  rw [Measure.map_apply (measurable_lapInv b) measurableSet_Iic, lap_cdf b t hb]
  set F := (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) with hF
  have hF01 : 0 ≤ F ∧ F ≤ 1 := by
    rw [hF]
    split_ifs with ht
    · have : Real.exp (t / b) < 1 := by
        rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos ht hb
      constructor
      · positivity
      · linarith
    · have : Real.exp (-t / b) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 ht]) hb.le
      have := Real.exp_pos (-t / b)
      constructor <;> linarith
  have hae : ((fun u : unitInterval => lapInv b u) ⁻¹' Iic t : Set unitInterval)
      =ᵐ[volume] (Iic (⟨F, hF01⟩ : unitInterval) : Set unitInterval) := by
    have h0 : ∀ᵐ u : unitInterval ∂volume, u ≠ 0 := by
      simp [ae_iff, measure_singleton]
    have h1 : ∀ᵐ u : unitInterval ∂volume, u ≠ 1 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [h0, h1] with u hu0 hu1
    have a : (0:ℝ) < u := lt_of_le_of_ne u.2.1 (fun h => hu0 (Subtype.ext h.symm))
    have c : (u:ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h => hu1 (Subtype.ext h))
    exact propext (lapInv_le_iff b t u hb a c)
  rw [measure_congr hae, unitInterval.volume_Iic]

lemma unif_le (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (volume : Measure unitInterval) {x | (x : ℝ) ≤ q} = ENNReal.ofReal q := by
  have : {x : unitInterval | (x : ℝ) ≤ q} = Iic (⟨q, h0, h1⟩ : unitInterval) := rfl
  rw [this, unitInterval.volume_Iic]

lemma int_dec {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (p : X → Prop) [DecidablePred p] (hp : MeasurableSet {x | p x}) (f : Bool → ℝ≥0∞) :
    ∫⁻ x, f (decide (p x)) ∂μ = μ {x | p x} * f true + (1 - μ {x | p x}) * f false := by
  have e : (fun x => f (decide (p x))) = fun x =>
      {x | p x}.indicator (fun _ => f true) x + {x | p x}ᶜ.indicator (fun _ => f false) x := by
    funext x
    by_cases h : p x <;> simp [h]
  rw [e, lintegral_add_left (measurable_const.indicator hp),
    lintegral_indicator_const hp, lintegral_indicator_const hp.compl, prob_compl_eq_one_sub hp,
    mul_comm, mul_comm (f false)]

/-! ### Measurability -/

instance : MeasurableSpace (List (ℕ × ℕ)) := ⊤
instance : DiscreteMeasurableSpace (List (ℕ × ℕ)) := ⟨fun _ => trivial⟩

def AS.tup (σ : AS) := (σ.e, σ.c, σ.f, σ.s, σ.H, σ.a, σ.bad)

instance : MeasurableSpace AS := MeasurableSpace.comap AS.tup inferInstance

lemma meas_tup : Measurable AS.tup := comap_measurable _

variable {α : Type*} [MeasurableSpace α]

lemma m_e : Measurable (fun σ : AS => σ.e) := measurable_fst.comp meas_tup
lemma m_c : Measurable (fun σ : AS => σ.c) := measurable_fst.comp (measurable_snd.comp meas_tup)
lemma m_f : Measurable (fun σ : AS => σ.f) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp meas_tup))
lemma m_s : Measurable (fun σ : AS => σ.s) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp meas_tup)))
lemma m_H : Measurable (fun σ : AS => σ.H) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp meas_tup))))
lemma m_a : Measurable (fun σ : AS => σ.a) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp meas_tup)))))
lemma m_bad : Measurable (fun σ : AS => σ.bad) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp meas_tup)))))

lemma m_mk {e : α → ℕ → ℝ} {c : α → ℕ → ℕ} {f : α → ℕ → Bool} {s : α → ℕ → ℕ}
    {H : α → List (ℕ × ℕ)} {a b : α → Bool} (he : Measurable e) (hc : Measurable c)
    (hf : Measurable f) (hs : Measurable s) (hH : Measurable H) (ha : Measurable a)
    (hb : Measurable b) :
    Measurable (fun x => AS.mk (e x) (c x) (f x) (s x) (H x) (a x) (b x)) :=
  measurable_comap_iff.2 (he.prodMk (hc.prodMk (hf.prodMk (hs.prodMk (hH.prodMk
    (ha.prodMk hb))))))

lemma m_update {γ : Type*} [MeasurableSpace γ] {g : α → ℕ → γ} {x : α → γ} (u : ℕ)
    (hg : Measurable g) (hx : Measurable x) :
    Measurable (fun a => Function.update (g a) u (x a)) := by
  refine measurable_pi_iff.2 fun w => ?_
  by_cases h : w = u
  · subst h; simpa using hx
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply w).comp hg

/-- Any function of two countable discrete quantities is measurable. -/
lemma m_two {β γ δ : Type*} [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [Countable β] [Countable γ] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (op : β → γ → δ) {a : α → β} {b : α → γ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => op (a x) (b x)) :=
  (measurable_of_countable (fun p : β × γ => op p.1 p.2)).comp (ha.prodMk hb)

lemma m_br (D Dh u : ℕ) {a : α → ℕ} {b : α → Bool} {g : α → AS} (ha : Measurable a)
    (hb : Measurable b) (hg : Measurable g) :
    Measurable (fun x => br D Dh u (a x) (b x) (g x)) := by
  have hc : Measurable (fun x => (g x).c u + a x) :=
    m_two (· + ·) ((measurable_pi_apply u).comp (m_c.comp hg)) ha
  have hf : Measurable (fun x => (g x).f u) := (measurable_pi_apply u).comp (m_f.comp hg)
  unfold br
  refine Measurable.ite (hf (measurableSet_singleton true)) hg ?_
  refine m_mk (m_e.comp hg) (m_update u (m_c.comp hg) hc) (m_update u (m_f.comp hg) hb)
    (m_s.comp hg) (m_H.comp hg) (m_a.comp hg) ?_
  exact m_two or (m_two or (m_bad.comp hg)
    (m_two (fun (b : Bool) (c : ℕ) => b && decide (c < D)) hb hc))
    (m_two (fun (b : Bool) (c : ℕ) => !b && decide (Dh ≤ c)) hb hc)

lemma m_setS (u : ℕ) {r : α → ℕ} {g : α → AS} (hr : Measurable r) (hg : Measurable g) :
    Measurable (fun x => ({ g x with s := Function.update (g x).s u (r x) } : AS)) :=
  m_mk (m_e.comp hg) (m_c.comp hg) (m_f.comp hg) (m_update u (m_s.comp hg) hr) (m_H.comp hg)
    (m_a.comp hg) (m_bad.comp hg)

lemma m_setEta (u : ℕ) {y : α → ℝ} {g : α → AS} (hy : Measurable y) (hg : Measurable g) :
    Measurable (fun x => setEta u (y x) (g x)) :=
  m_mk (m_update u (m_e.comp hg) hy) (m_c.comp hg) (m_f.comp hg)
    (m_update u (m_s.comp hg) measurable_const) (m_H.comp hg) (m_a.comp hg) (m_bad.comp hg)

lemma m_pre (u v : ℕ) {g : α → AS} (hg : Measurable g) :
    Measurable (fun x => pre u v (g x)) := by
  have h : Measurable (fun x => !(g x).f u && !(g x).f v) :=
    m_two (fun a b => !a && !b) ((measurable_pi_apply u).comp (m_f.comp hg))
      ((measurable_pi_apply v).comp (m_f.comp hg))
  refine m_mk (m_e.comp hg) (m_c.comp hg) (m_f.comp hg) (m_s.comp hg) ?_ h (m_bad.comp hg)
  exact m_two (fun (b : Bool) (H : List (ℕ × ℕ)) => if b then H ++ [(u, v)] else H) h
    (m_H.comp hg)

lemma m_aval {g : α → AS} (hg : Measurable g) : Measurable (fun x => aval (g x)) :=
  (measurable_of_countable (fun b : Bool => if b then 1 else 0)).comp (m_a.comp hg)

lemma m_p0 (τ ε : ℝ) {η : α → ℝ} {c : α → ℕ} (hη : Measurable η) (hc : Measurable c) :
    Measurable (fun x => p0val τ ε (η x) (c x)) := by
  have hc' : Measurable (fun x => ((c x : ℕ) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hc
  have ht : Measurable (fun x => τ + η x - (c x : ℝ)) := (hη.const_add τ).sub hc'
  unfold p0val
  refine Measurable.ite (measurableSet_le measurable_const ht) ?_ ?_
  · exact (Real.measurable_exp.comp (ht.mul_const _).neg).div_const _
  · exact ((Real.measurable_exp.comp (ht.mul_const _)).div_const _).const_sub _

/-! ### The noise-driven version of the abstract algorithm -/

variable (D Dh : ℕ) (τ ε : ℝ)

noncomputable def skipC (u r : ℕ) (σ : AS) (U : ℝ) : Bool :=
  decide (0 < r - σ.s u ∧
    geomOfUniform (p0val τ ε (σ.e u) (σ.c u)) U ≤ r - σ.s u)

noncomputable def procC (u : ℕ) (σ : AS) (ξ : ℝ) : Bool :=
  decide (τ + σ.e u < ((σ.c u + aval σ : ℕ) : ℝ) + ξ)

noncomputable def nstepP (u : ℕ) (x : ℝ × ℝ) (σ : AS) : AS :=
  br D Dh u (aval σ) (procC τ u σ x.1) { σ with s := Function.update σ.s u (σ.s u + 1) }

noncomputable def nstep : AOp → ℝ × ℝ → AS → AS
  | .eta u, x, σ => setEta u x.1 σ
  | .skip u r, x, σ =>
      br D Dh u 0 (skipC τ ε u r σ x.2) { σ with s := Function.update σ.s u r }
  | .procA u v, x, σ => nstepP D Dh τ u x (pre u v σ)
  | .procB v, x, σ => nstepP D Dh τ v x σ

lemma m_tstep (o : AOp) :
    Measurable (fun p : AS × unitInterval => tstep D Dh τ ε o p.2 p.1) := by
  have hx : Measurable (fun p : AS × unitInterval => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hg : Measurable (fun p : AS × unitInterval => p.1) := measurable_fst
  have key : ∀ (u : ℕ) (a L s' : AS × unitInterval → ℕ) (g : AS × unitInterval → AS),
      Measurable a → Measurable L → Measurable s' → Measurable g →
      Measurable (fun p => gstep D Dh τ ε u (a p) (L p) (s' p) (p.2 : ℝ) (g p)) := by
    intro u a L s' g ha hL hs hg
    have hc : Measurable (fun p => (g p).c u + a p) :=
      m_two (· + ·) ((measurable_pi_apply u).comp (m_c.comp hg)) ha
    have hp := m_p0 τ ε ((measurable_pi_apply u).comp (m_e.comp hg)) hc
    have hq : Measurable (fun p => qval (p0val τ ε ((g p).e u) ((g p).c u + a p)) (L p)) := by
      unfold qval
      have hL' : Measurable (fun p => ((L p : ℕ) : ℝ)) :=
        (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hL
      exact (Real.measurable_exp.comp (hL'.mul (Real.measurable_log.comp
        (hp.const_sub 1)))).const_sub 1
    unfold gstep
    refine m_br D Dh u ha ?_ (m_setS u hs hg)
    refine measurable_to_bool ?_
    have : (fun p => decide ((p.2 : ℝ) ≤ qval (p0val τ ε ((g p).e u) ((g p).c u + a p)) (L p)))
        ⁻¹' {true}
        = {p | (p.2 : ℝ) ≤ qval (p0val τ ε ((g p).e u) ((g p).c u + a p)) (L p)} := by
      ext; simp
    rw [this]; exact measurableSet_le hx hq
  have hs : ∀ u, Measurable (fun p : AS × unitInterval => p.1.s u) :=
    fun u => (measurable_pi_apply u).comp (m_s.comp hg)
  cases o with
  | eta u => exact m_setEta u ((measurable_lapInv _).comp measurable_snd) hg
  | skip u r =>
    exact key u _ _ _ _ measurable_const
      ((measurable_of_countable (fun n : ℕ => r - n)).comp (hs u)) measurable_const hg
  | procA u v =>
    exact key u _ _ _ _ (m_aval (m_pre u v hg)) measurable_const
      ((measurable_of_countable (fun n : ℕ => n + 1)).comp (hs u)) (m_pre u v hg)
  | procB v =>
    exact key v _ _ _ _ (m_aval hg) measurable_const
      ((measurable_of_countable (fun n : ℕ => n + 1)).comp (hs v)) hg

lemma m_nstep (o : AOp) :
    Measurable (fun p : AS × (ℝ × ℝ) => nstep D Dh τ ε o p.2 p.1) := by
  have hg : Measurable (fun p : AS × (ℝ × ℝ) => p.1) := measurable_fst
  have key : ∀ (u : ℕ) (g : AS × (ℝ × ℝ) → AS), Measurable g →
      Measurable (fun p => nstepP D Dh τ u p.2 (g p)) := by
    intro u g hg
    unfold nstepP
    have hs : Measurable (fun p => (g p).s u) := (measurable_pi_apply u).comp (m_s.comp hg)
    refine m_br D Dh u (m_aval hg) ?_ (m_setS u
      ((measurable_of_countable (fun n : ℕ => n + 1)).comp hs) hg)
    unfold procC
    refine measurable_to_bool ?_
    have hc : Measurable (fun p => (((g p).c u + aval (g p) : ℕ) : ℝ)) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (m_two (· + ·) ((measurable_pi_apply u).comp (m_c.comp hg)) (m_aval hg))
    have : (fun p => decide (τ + (g p).e u < (((g p).c u + aval (g p) : ℕ) : ℝ) + p.2.1))
        ⁻¹' {true} = {p | τ + (g p).e u < (((g p).c u + aval (g p) : ℕ) : ℝ) + p.2.1} := by
      ext; simp
    rw [this]
    exact measurableSet_lt (((measurable_pi_apply u).comp (m_e.comp hg)).const_add τ)
      (hc.add (measurable_fst.comp measurable_snd))
  cases o with
  | eta u => exact m_setEta u (measurable_fst.comp measurable_snd) hg
  | skip u r =>
    refine m_br D Dh u measurable_const ?_ (m_setS u measurable_const hg)
    unfold skipC
    have hL : Measurable (fun p : AS × (ℝ × ℝ) => r - p.1.s u) :=
      (measurable_of_countable (fun n : ℕ => r - n)).comp
        ((measurable_pi_apply u).comp (m_s.comp hg))
    have hp : Measurable (fun p : AS × (ℝ × ℝ) => p0val τ ε (p.1.e u) (p.1.c u)) :=
      m_p0 τ ε ((measurable_pi_apply u).comp (m_e.comp hg))
        ((measurable_pi_apply u).comp (m_c.comp hg))
    refine measurable_to_bool ?_
    have : (fun p : AS × (ℝ × ℝ) => decide (0 < r - p.1.s u ∧
          geomOfUniform (p0val τ ε (p.1.e u) (p.1.c u)) p.2.2 ≤ r - p.1.s u)) ⁻¹' {true}
        = {p | 0 < r - p.1.s u} ∩
          {p | geomOfUniform (p0val τ ε (p.1.e u) (p.1.c u)) p.2.2 ≤ r - p.1.s u} := by
      ext; simp
    rw [this]
    exact (hL (MeasurableSet.of_discrete (s := {n | 0 < n}))).inter
      (meas_geom hp (measurable_snd.comp measurable_snd) hL)
  | procA u v => exact key u _ (m_pre u v hg)
  | procB v => exact key v _ hg

/-! ### The two kernels agree -/

noncomputable def μN (c : ℕ) : Measure (ℝ × ℝ) :=
  (laplace (if c = 0 then 2 / ε else 4 / ε)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

lemma μN_prob (hε : 0 < ε) (c : ℕ) : IsProbabilityMeasure (μN ε c) := by
  have : IsProbabilityMeasure (laplace (if c = 0 then 2 / ε else 4 / ε)) := by
    split <;> exact NodeStableProj.Dev.Lap.lap_prob _ (by positivity)
  unfold μN; infer_instance

def AOp.isEta : AOp → Bool
  | .eta _ => true
  | _ => false

lemma kernel_eq (hε : 0 < ε) (o : AOp) (c : ℕ) (hc : c = 0 ↔ o.isEta = true) (σ : AS)
    (ψ : AS → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ x, ψ (tstep D Dh τ ε o x σ) ∂(volume : Measure unitInterval)
      = ∫⁻ x, ψ (nstep D Dh τ ε o x σ) ∂μN ε c := by
  have h2 : 0 < 2 / ε := by positivity
  have h4 : 0 < 4 / ε := by positivity
  have := NodeStableProj.Dev.Lap.lap_prob _ h2
  have := NodeStableProj.Dev.Lap.lap_prob _ h4
  have := μN_prob ε hε c
  have hm : Measurable (fun x => ψ (nstep D Dh τ ε o x σ)) :=
    hψ.comp ((m_nstep D Dh τ ε o).comp (measurable_const.prodMk measurable_id))
  have proc : ∀ (u : ℕ) (σ' : AS),
      ∫⁻ x : unitInterval, ψ (gstep D Dh τ ε u (aval σ') 1 (σ'.s u + 1) x σ') =
      ∫⁻ x, ψ (nstepP D Dh τ u x σ')
        ∂((laplace (4 / ε)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    intro u σ'
    set F : Bool → ℝ≥0∞ := fun b => ψ (br D Dh u (aval σ') b
      { σ' with s := Function.update σ'.s u (σ'.s u + 1) }) with hF
    have hp := p0val_mem τ ε (σ'.e u) hε (σ'.c u + aval σ')
    have hq : qval (p0val τ ε (σ'.e u) (σ'.c u + aval σ')) 1
        = p0val τ ε (σ'.e u) (σ'.c u + aval σ') := by
      rw [qval_eq _ hp.2]; ring
    have hl : ∫⁻ x : unitInterval, ψ (gstep D Dh τ ε u (aval σ') 1 (σ'.s u + 1) x σ')
        = ∫⁻ x : unitInterval, F (decide ((x : ℝ)
            ≤ p0val τ ε (σ'.e u) (σ'.c u + aval σ'))) := by
      refine lintegral_congr fun x => ?_
      unfold gstep; rw [hq]
    have hm1 : MeasurableSet {x : unitInterval |
        (x : ℝ) ≤ p0val τ ε (σ'.e u) (σ'.c u + aval σ')} :=
      measurableSet_le measurable_subtype_coe measurable_const
    have hm2 : MeasurableSet {ξ : ℝ |
        τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ} :=
      measurableSet_lt measurable_const (measurable_const.add measurable_id)
    have hr : ∫⁻ x, ψ (nstepP D Dh τ u x σ')
          ∂((laplace (4 / ε)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        = ∫⁻ ξ, F (decide (τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ))
            ∂laplace (4 / ε) := by
      have hmF : Measurable (fun ξ => F (decide
          (τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ))) := by
        refine (measurable_of_countable F).comp (measurable_to_bool ?_)
        have : (fun ξ => decide (τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ)) ⁻¹' {true}
            = {ξ : ℝ | τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ} := by ext; simp
        rw [this]; exact hm2
      exact (measurePreserving_fst (μ := laplace (4 / ε))
        (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).lintegral_comp hmF
    rw [hl, hr, int_dec volume (fun x : unitInterval =>
        (x : ℝ) ≤ p0val τ ε (σ'.e u) (σ'.c u + aval σ')) hm1 F,
      int_dec (laplace (4 / ε)) (fun ξ => τ + σ'.e u < ((σ'.c u + aval σ' : ℕ) : ℝ) + ξ) hm2 F,
      unif_le _ hp.1.le hp.2.le, lap_p0 τ ε _ hε]
    rfl
  cases o with
  | eta u =>
    have hc0 : c = 0 := hc.2 rfl
    subst hc0
    have hmy : Measurable (fun y => ψ (setEta u y σ)) :=
      hψ.comp (m_setEta u measurable_id measurable_const)
    have hr : ∫⁻ x, ψ (nstep D Dh τ ε (.eta u) x σ) ∂μN ε 0
        = ∫⁻ y, ψ (setEta u y σ) ∂laplace (2 / ε) := by
      unfold μN
      rw [if_pos rfl]
      exact (measurePreserving_fst (μ := laplace (2 / ε))
        (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).lintegral_comp hmy
    rw [hr, ← map_lapInv _ h2, lintegral_map hmy (measurable_lapInv _)]
    rfl
  | skip u r =>
    have hc0 : c ≠ 0 := fun h => by have := hc.1 h; simp [AOp.isEta] at this
    set L := r - σ.s u with hL
    set F : Bool → ℝ≥0∞ := fun b => ψ (br D Dh u 0 b
      { σ with s := Function.update σ.s u r }) with hF
    set p := p0val τ ε (σ.e u) (σ.c u) with hpdef
    have hp : 0 < p ∧ p < 1 := p0val_mem τ ε (σ.e u) hε (σ.c u)
    have hq : qval p L = 1 - (1 - p) ^ L := qval_eq _ hp.2 L
    have hq0 : 0 ≤ qval p L := by
      rw [hq]; have := pow_le_one₀ (n := L) (a := 1 - p) (by linarith) (by linarith); linarith
    have hq1 : qval p L ≤ 1 := by
      rw [hq]; have := pow_nonneg (a := 1 - p) (by linarith) L; linarith
    have hl : ∫⁻ x : unitInterval, ψ (tstep D Dh τ ε (.skip u r) x σ)
        = ∫⁻ x : unitInterval, F (decide ((x : ℝ) ≤ qval p L)) := rfl
    have hm1 : MeasurableSet {x : unitInterval | (x : ℝ) ≤ qval p L} :=
      measurableSet_le measurable_subtype_coe measurable_const
    have hm2 : MeasurableSet {U : ℝ | 0 < L ∧ geomOfUniform p U ≤ L} :=
      (MeasurableSet.const _).inter (meas_geom measurable_const measurable_id measurable_const)
    have hmF : Measurable (fun U => F (decide (0 < L ∧ geomOfUniform p U ≤ L))) := by
      refine (measurable_of_countable F).comp (measurable_to_bool ?_)
      have : (fun U => decide (0 < L ∧ geomOfUniform p U ≤ L)) ⁻¹' {true}
          = {U : ℝ | 0 < L ∧ geomOfUniform p U ≤ L} := by ext; simp
      rw [this]; exact hm2
    have hr : ∫⁻ x, ψ (nstep D Dh τ ε (.skip u r) x σ) ∂μN ε c
        = ∫⁻ U, F (decide (0 < L ∧ geomOfUniform p U ≤ L))
            ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      unfold μN
      rw [if_neg hc0]
      exact (measurePreserving_snd (μ := laplace (4 / ε))
        (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).lintegral_comp hmF
    have hmeas : (volume.restrict (Set.Icc (0 : ℝ) 1)) {U | 0 < L ∧ geomOfUniform p U ≤ L}
        = ENNReal.ofReal (qval p L) := by
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · have e : {U : ℝ | 0 < L ∧ geomOfUniform p U ≤ L} = ∅ := by
          ext; simp [h0]
        rw [e, hq, h0]; simp
      · have e : {U : ℝ | 0 < L ∧ geomOfUniform p U ≤ L} = {U | geomOfUniform p U ≤ L} := by
          ext; simp [h0]
        rw [e, hq, unif_geom p hp.1 hp.2.le L h0]
    rw [hl, hr, int_dec volume (fun x : unitInterval => (x : ℝ) ≤ qval p L) hm1 F,
      int_dec _ (fun U => 0 < L ∧ geomOfUniform p U ≤ L) hm2 F, unif_le _ hq0 hq1, hmeas]
  | procA u v =>
    have hc0 : c ≠ 0 := fun h => by have := hc.1 h; simp [AOp.isEta] at this
    unfold μN
    rw [if_neg hc0]
    exact proc u (pre u v σ)
  | procB v =>
    have hc0 : c ≠ 0 := fun h => by have := hc.1 h; simp [AOp.isEta] at this
    unfold μN
    rw [if_neg hc0]
    exact proc v σ

noncomputable def Kt : List AOp → (AS → ℝ≥0∞) → AS → ℝ≥0∞
  | [], φ, σ => φ σ
  | o :: os, φ, σ => ∫⁻ x : unitInterval, Kt os φ (tstep D Dh τ ε o x σ)

noncomputable def Kn : List AOp → (ℕ → ℕ) → (AS → ℝ≥0∞) → AS → ℝ≥0∞
  | [], _, φ, σ => φ σ
  | o :: os, k, φ, σ =>
      ∫⁻ x, Kn os (Function.update k o.vtx (k o.vtx + 1)) φ (nstep D Dh τ ε o x σ)
        ∂μN ε (k o.vtx)

/-- Each operation is the first one on its vertex exactly when it draws the threshold noise. -/
def WF : List AOp → (ℕ → ℕ) → Prop
  | [], _ => True
  | o :: os, k => (k o.vtx = 0 ↔ o.isEta = true) ∧ WF os (Function.update k o.vtx (k o.vtx + 1))

lemma m_Kn (hε : 0 < ε) (os : List AOp) (φ : AS → ℝ≥0∞) (hφ : Measurable φ) :
    ∀ k, Measurable (Kn D Dh τ ε os k φ) := by
  induction os with
  | nil => intro _; exact hφ
  | cons o os ih =>
    intro k
    have := μN_prob ε hε (k o.vtx)
    exact Measurable.lintegral_prod_right' (ν := μN ε (k o.vtx))
      ((ih _).comp (m_nstep D Dh τ ε o))

lemma Kt_eq_Kn (hε : 0 < ε) (φ : AS → ℝ≥0∞) (hφ : Measurable φ) (os : List AOp) :
    ∀ k σ, WF os k → Kt D Dh τ ε os φ σ = Kn D Dh τ ε os k φ σ := by
  induction os with
  | nil => intros; rfl
  | cons o os ih =>
    intro k σ h
    show ∫⁻ x : unitInterval, Kt D Dh τ ε os φ (tstep D Dh τ ε o x σ) = _
    rw [lintegral_congr fun x : unitInterval => ih _ (tstep D Dh τ ε o x σ) h.2]
    exact kernel_eq D Dh τ ε hε o (k o.vtx) h.1 σ _ (m_Kn D Dh τ ε hε os φ hφ _)

/-! ### Lazy sampling on both sides -/

open NodeStableProj.Dev.B1law in
noncomputable def tops (N : ℕ) : (os : List AOp) → (j : ℕ) → j + os.length = N →
    List (Op Unit (Fin N) unitInterval AS)
  | [], _, _ => []
  | o :: os, j, h =>
      ⟨((), ⟨j, by rw [List.length_cons] at h; omega⟩),
        fun _ σ x => tstep D Dh τ ε o x σ⟩ ::
        tops N os (j + 1) (by rw [List.length_cons] at h; omega)

open NodeStableProj.Dev.B1law

lemma tops_run (N : ℕ) (t : ℕ → unitInterval) (os : List AOp) :
    ∀ j h σ, run (tops D Dh τ ε N os j h) σ (fun _ i => t i) = trun D Dh τ ε t os j σ := by
  induction os with
  | nil => intros; rfl
  | cons o os ih => intro j h σ; exact ih _ _ _

lemma tops_mem (N : ℕ) (os : List AOp) :
    ∀ j h, ∀ z ∈ tops D Dh τ ε N os j h, j ≤ (z.i.2 : ℕ) ∧ ∃ o, z.F = fun _ σ
      (x : unitInterval) => tstep D Dh τ ε o x σ := by
  induction os with
  | nil => intro j h z hz; simp [tops] at hz
  | cons o os ih =>
    intro j h z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨le_rfl, o, rfl⟩
    · obtain ⟨a, b⟩ := ih _ _ z hz
      exact ⟨by omega, b⟩

lemma tops_nodup (N : ℕ) (os : List AOp) :
    ∀ j h, ((tops D Dh τ ε N os j h).map Op.i).Nodup := by
  induction os with
  | nil => intros; simp [tops]
  | cons o os ih =>
    intro j h
    simp only [tops, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih _ _⟩
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
    have := (tops_mem D Dh τ ε N os _ _ z hz).1
    rw [e] at this
    simp only at this
    omega

lemma tops_K (N : ℕ) (φ : AS → ℝ≥0∞) (ω : Unit → Fin N → unitInterval) (os : List AOp) :
    ∀ j h σ, K (fun _ : Fin N => (volume : Measure unitInterval)) (tops D Dh τ ε N os j h)
      (fun _ b => φ b) ω σ = Kt D Dh τ ε os φ σ := by
  induction os with
  | nil => intros; rfl
  | cons o os ih =>
    intro j h σ
    exact lintegral_congr fun x => ih _ _ _

lemma tape_map (N : ℕ) :
    MeasurePreserving (fun (t : ℕ → unitInterval) (_ : Unit) (i : Fin N) => t i) tapeLaw
      (Measure.pi fun _ : Unit => Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) := by
  have h1 : MeasurePreserving (fun (t : ℕ → unitInterval) (i : Fin N) => t i) tapeLaw
      (Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) := by
    have hm : Measurable (fun (t : ℕ → unitInterval) (i : Fin N) => t i) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    let s' : ℕ → Set unitInterval := fun n => if h : n < N then s ⟨n, h⟩ else univ
    have e : (fun (t : ℕ → unitInterval) (i : Fin N) => t i) ⁻¹' Set.univ.pi s
        = Set.pi (Finset.range N : Set ℕ) s' := by
      ext t
      simp only [Set.mem_preimage, Set.mem_pi, mem_univ, true_implies, Finset.coe_range,
        mem_Iio, s']
      constructor
      · intro h n hn; rw [dif_pos hn]; exact h ⟨n, hn⟩
      · intro h i; have := h i i.2; rwa [dif_pos i.2] at this
    rw [e]
    unfold tapeLaw
    rw [Measure.infinitePi_pi]
    · rw [Finset.prod_range]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [s']
    · intro n hn
      simp only [s', dif_pos (Finset.mem_range.1 hn)]
      exact hs _
  exact (MeasurePreserving.symm _ (measurePreserving_funUnique
    (Measure.pi fun _ : Fin N => (volume : Measure unitInterval)) Unit)).comp h1

lemma tape_side (φ : AS → ℝ≥0∞) (hφ : Measurable φ) (os : List AOp) (σ : AS) :
    ∫⁻ t, φ (trun D Dh τ ε t os 0 σ) ∂tapeLaw = Kt D Dh τ ε os φ σ := by
  set N := os.length with hN
  set ops := tops D Dh τ ε N os 0 (by omega) with hops
  have hmem := tops_mem D Dh τ ε N os 0 (by omega)
  have hm : ∀ z ∈ ops, OpMeas z := by
    intro z hz
    obtain ⟨_, o, e⟩ := hmem z hz
    unfold OpMeas
    rw [e]
    exact (m_tstep D Dh τ ε o).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hrm : Measurable (fun ω => φ (run ops σ ω)) :=
    hφ.comp (run_meas ops hm (fun _ => σ) measurable_const)
  have h1 : ∫⁻ t, φ (trun D Dh τ ε t os 0 σ) ∂tapeLaw
      = ∫⁻ ω, φ (run ops σ ω) ∂B1law.P (ι := Unit)
          (fun _ : Fin N => (volume : Measure unitInterval)) := by
    unfold B1law.P
    rw [← (tape_map N).lintegral_comp hrm]
    refine lintegral_congr fun t => ?_
    rw [hops, tops_run]
  have hF : ∀ o ∈ ops, ∀ o' ∈ ops, Ind o.i o'.F := by
    intro o _ o' ho' ω x
    obtain ⟨_, a, e⟩ := hmem o' ho'
    rw [e]
  rw [h1, lazy (fun _ : Fin N => (volume : Measure unitInterval)) ops hm (fun _ b => φ b)
    (hφ.comp measurable_snd) (fun _ => σ) measurable_const (tops_nodup D Dh τ ε N os _ _) hF
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)]
  rw [hops]
  simp only [tops_K]
  have : IsProbabilityMeasure (B1law.P (ι := Unit)
      (fun _ : Fin N => (volume : Measure unitInterval))) := by
    unfold B1law.P; infer_instance
  rw [lintegral_const, measure_univ, mul_one]

/-! The noise side. -/

def bumpk (k : ℕ → ℕ) (u : ℕ) : ℕ → ℕ := Function.update k u (k u + 1)

noncomputable def nrun (ν : ℕ → ℕ → ℝ × ℝ) : List AOp → (ℕ → ℕ) → AS → AS
  | [], _, σ => σ
  | o :: os, k, σ =>
      nrun ν os (bumpk k o.vtx) (nstep D Dh τ ε o (ν o.vtx (k o.vtx)) σ)

def cnt (u : ℕ) (os : List AOp) : ℕ := os.countP fun o => decide (o.vtx = u)

lemma cnt_cons (u : ℕ) (o : AOp) (os : List AOp) :
    cnt u (o :: os) = cnt u os + if o.vtx = u then 1 else 0 := by
  unfold cnt; rw [List.countP_cons]; simp

section
variable {V : Finset ℕ} {M : ℕ} (u0 : ↥V) (hM : 0 < M)

def cd (u j : ℕ) : ↥V × Fin M :=
  (if h : u ∈ V then ⟨u, h⟩ else u0, if h : j < M then ⟨j, h⟩ else ⟨0, hM⟩)

noncomputable def nops : List AOp → (ℕ → ℕ) → List (Op ↥V (Fin M) (ℝ × ℝ) AS)
  | [], _ => []
  | o :: os, k =>
      ⟨cd u0 hM o.vtx (k o.vtx), fun _ σ x => nstep D Dh τ ε o x σ⟩ ::
        nops os (bumpk k o.vtx)

/-- Every coordinate used stays inside the noise space. -/
def Fits (V : Finset ℕ) (M : ℕ) (os : List AOp) (k : ℕ → ℕ) : Prop :=
  (∀ o ∈ os, o.vtx ∈ V) ∧ ∀ u ∈ V, k u + cnt u os ≤ M

lemma Fits.tail {o : AOp} {os : List AOp} {k : ℕ → ℕ} (h : Fits V M (o :: os) k) :
    Fits V M os (bumpk k o.vtx) ∧ o.vtx ∈ V ∧ k o.vtx < M := by
  have ho := h.1 o List.mem_cons_self
  have h2 := h.2 o.vtx ho
  rw [cnt_cons, if_pos rfl] at h2
  refine ⟨⟨fun a ha => h.1 a (List.mem_cons_of_mem _ ha), fun u hu => ?_⟩, ho, by omega⟩
  have := h.2 u hu
  rw [cnt_cons] at this
  unfold bumpk
  by_cases e : o.vtx = u
  · subst e; rw [Function.update_self]; rw [if_pos rfl] at this; omega
  · rw [Function.update_of_ne (Ne.symm e)]; rw [if_neg e] at this; omega

lemma cd_inj {u j u' j' : ℕ} (hu : u ∈ V) (hj : j < M) (hu' : u' ∈ V) (hj' : j' < M)
    (e : cd u0 hM u j = cd u0 hM u' j') : u = u' ∧ j = j' := by
  unfold cd at e
  rw [dif_pos hu, dif_pos hj, dif_pos hu', dif_pos hj'] at e
  simpa using e

lemma nops_mem (os : List AOp) : ∀ k, Fits V M os k → ∀ z ∈ nops D Dh τ ε u0 hM os k,
    (∃ u j, z.i = cd u0 hM u j ∧ u ∈ V ∧ j < M ∧ k u ≤ j) ∧
    ∃ o, z.F = fun _ σ x => nstep D Dh τ ε o x σ := by
  induction os with
  | nil => intro k _ z hz; simp [nops] at hz
  | cons o os ih =>
    intro k h z hz
    obtain ⟨ht, hv, hlt⟩ := h.tail
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨⟨o.vtx, k o.vtx, rfl, hv, hlt, le_rfl⟩, o, rfl⟩
    · obtain ⟨⟨u, j, e, hu, hj, hk⟩, hF⟩ := ih _ ht z hz
      refine ⟨⟨u, j, e, hu, hj, le_trans ?_ hk⟩, hF⟩
      unfold bumpk
      by_cases e' : u = o.vtx
      · subst e'; rw [Function.update_self]; omega
      · rw [Function.update_of_ne e']

lemma nops_nodup (os : List AOp) : ∀ k, Fits V M os k →
    ((nops D Dh τ ε u0 hM os k).map Op.i).Nodup := by
  induction os with
  | nil => intros; simp [nops]
  | cons o os ih =>
    intro k h
    obtain ⟨ht, hv, hlt⟩ := h.tail
    simp only [nops, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih _ ht⟩
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
    obtain ⟨⟨u, j, e', hu, hj, hk⟩, _⟩ := nops_mem D Dh τ ε u0 hM os _ ht z hz
    obtain ⟨a, b⟩ := cd_inj u0 hM hu hj hv hlt (e'.symm.trans e)
    subst a b
    simp [bumpk] at hk

lemma nops_run (os : List AOp) (ν : ℕ → ℕ → ℝ × ℝ) (ω : ↥V → Fin M → ℝ × ℝ)
    (hν : ∀ u ∈ V, ∀ j < M, ν u j = ω (cd u0 hM u j).1 (cd u0 hM u j).2) :
    ∀ k σ, Fits V M os k →
      run (nops D Dh τ ε u0 hM os k) σ ω = nrun D Dh τ ε ν os k σ := by
  induction os with
  | nil => intros; rfl
  | cons o os ih =>
    intro k σ h
    obtain ⟨ht, hv, hlt⟩ := h.tail
    show run (nops D Dh τ ε u0 hM os (bumpk k o.vtx))
        (nstep D Dh τ ε o (ω (cd u0 hM o.vtx (k o.vtx)).1 (cd u0 hM o.vtx (k o.vtx)).2) σ) ω
      = nrun D Dh τ ε ν os (bumpk k o.vtx) (nstep D Dh τ ε o (ν o.vtx (k o.vtx)) σ)
    rw [← hν _ hv _ hlt]
    exact ih _ _ ht

lemma nops_K (μ : Fin M → Measure (ℝ × ℝ)) (hμ : ∀ j, μ j = μN ε j)
    (φ : AS → ℝ≥0∞) (ω : ↥V → Fin M → ℝ × ℝ) (os : List AOp) : ∀ k σ, Fits V M os k →
    K μ (nops D Dh τ ε u0 hM os k) (fun _ b => φ b) ω σ = Kn D Dh τ ε os k φ σ := by
  induction os with
  | nil => intros; rfl
  | cons o os ih =>
    intro k σ h
    obtain ⟨ht, hv, hlt⟩ := h.tail
    have e : μ (cd u0 hM o.vtx (k o.vtx)).2 = μN ε (k o.vtx) := by
      rw [hμ]; unfold cd; rw [dif_pos hlt]
    show ∫⁻ x, K μ (nops D Dh τ ε u0 hM os (bumpk k o.vtx)) (fun _ b => φ b) ω
        (nstep D Dh τ ε o x σ) ∂μ (cd u0 hM o.vtx (k o.vtx)).2 = _
    rw [e]
    exact lintegral_congr fun x => ih _ _ ht

lemma noise_side (hε : 0 < ε) (φ : AS → ℝ≥0∞) (hφ : Measurable φ) (os : List AOp) (σ : AS)
    (k : ℕ → ℕ) (h : Fits V M os k) :
    ∫⁻ ω, φ (run (nops D Dh τ ε u0 hM os k) σ ω)
        ∂(Measure.pi fun _ : ↥V => Measure.pi fun j : Fin M => μN ε j)
      = Kn D Dh τ ε os k φ σ := by
  have : ∀ j : Fin M, IsProbabilityMeasure (μN ε j) := fun j => μN_prob ε hε j
  set ops := nops D Dh τ ε u0 hM os k with hops
  have hmem := nops_mem D Dh τ ε u0 hM os k h
  have hm : ∀ z ∈ ops, OpMeas z := by
    intro z hz
    obtain ⟨_, o, e⟩ := hmem z hz
    unfold OpMeas
    rw [e]
    exact (m_nstep D Dh τ ε o).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hF : ∀ o ∈ ops, ∀ o' ∈ ops, Ind o.i o'.F := by
    intro o _ o' ho' ω x
    obtain ⟨_, a, e⟩ := hmem o' ho'
    rw [e]
  have := lazy (fun j : Fin M => μN ε j) ops hm (fun _ b => φ b)
    (hφ.comp measurable_snd) (fun _ => σ) measurable_const (nops_nodup D Dh τ ε u0 hM os k h)
    hF (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  unfold B1law.P at this
  rw [this, hops]
  simp only [nops_K D Dh τ ε u0 hM (fun j : Fin M => μN ε j) (fun _ => rfl) φ _ os k σ h]
  rw [lintegral_const, measure_univ, mul_one]

lemma nrun_meas (os : List AOp) (σ : AS) (k : ℕ → ℕ) (h : Fits V M os k) :
    Measurable (fun ω : ↥V → Fin M → ℝ × ℝ => run (nops D Dh τ ε u0 hM os k) σ ω) := by
  refine run_meas _ (fun z hz => ?_) (fun _ => σ) measurable_const
  obtain ⟨_, o, e⟩ := nops_mem D Dh τ ε u0 hM os k h z hz
  unfold OpMeas
  rw [e]
  exact (m_nstep D Dh τ ε o).comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

end

end NodeStableProj.Dev.Prog
end

section
/-! Lemma B.1 (sorted input): the program has the output law of Algorithm 5 and runs in linear
time. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.Dev.Prog
open NodeStableProj.Main PrivLearn.Generic NodeStableProj.Dev.B1law

/-! ### The greedy fallback rule -/

noncomputable def Fg (Dh : ℕ) (G : Graph) : Graph :=
  G.withEdges (toE (greedy Dh (lexEdges G)).2)

lemma toE_append (l : List (ℕ × ℕ)) (u v : ℕ) :
    toE (l ++ [(u, v)]) = insert s(u, v) (toE l) := by
  unfold toE
  rw [List.map_append, List.toFinset_append, List.map_singleton, List.toFinset_cons,
    List.toFinset_nil, Finset.union_comm]
  rfl

lemma mem_lexPairs (V : Finset ℕ) (p : ℕ × ℕ) :
    p ∈ lexPairs V ↔ p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2 := by
  constructor
  · intro h
    obtain ⟨a, b, c⟩ := NodeStableProj.Dev.L36.lexPairs_lt V p h
    exact ⟨b, c, a⟩
  · rintro ⟨a, b, c⟩
    unfold lexPairs
    rw [List.mem_flatMap]
    refine ⟨p.1, (Finset.mem_sort _).2 a, ?_⟩
    rw [List.mem_map]
    exact ⟨p.2, List.mem_filter.2 ⟨(Finset.mem_sort _).2 b, by simpa using c⟩, rfl⟩

lemma mem_lexEdges (G : Graph) (p : ℕ × ℕ) :
    p ∈ lexEdges G ↔ (p.1 ∈ G.V ∧ p.2 ∈ G.V ∧ p.1 < p.2) ∧ s(p.1, p.2) ∈ G.E := by
  unfold lexEdges
  rw [List.mem_filter, mem_lexPairs, decide_eq_true_eq]

lemma lexEdges_nodup (G : Graph) : (lexEdges G).Nodup :=
  (NodeStableProj.Dev.L36.lexPairs_nodup G.V).filter _

lemma card_filter_insert (H : Finset (Sym2 ℕ)) (e : Sym2 ℕ) (u : ℕ) (he : e ∉ H) :
    ((insert e H).filter (fun x => u ∈ x)).card =
      (H.filter (fun x => u ∈ x)).card + (if u ∈ e then 1 else 0) := by
  rw [Finset.filter_insert]
  by_cases hu : u ∈ e
  · rw [if_pos hu, if_pos hu, Finset.card_insert_of_notMem (by simp [he])]
  · rw [if_neg hu, if_neg hu]; simp

structure GI (Dh : ℕ) (done : List (ℕ × ℕ)) (g : (ℕ → ℕ) × List (ℕ × ℕ)) : Prop where
  sub : ∀ p ∈ g.2, p ∈ done
  deg : ∀ w, g.1 w = ((toE g.2).filter (fun e => w ∈ e)).card
  le : ∀ w, g.1 w ≤ Dh
  full : ∀ p ∈ done, p ∉ g.2 → Dh ≤ g.1 p.1 ∨ Dh ≤ g.1 p.2

lemma GI_step (Dh : ℕ) (done : List (ℕ × ℕ)) (g : (ℕ → ℕ) × List (ℕ × ℕ)) (p : ℕ × ℕ)
    (h : GI Dh done g) (hp : p ∉ done) (hlt : p.1 < p.2) (hdone : ∀ q ∈ done, q.1 < q.2) :
    GI Dh (done ++ [p]) (gstepG Dh g p) := by
  unfold gstepG
  by_cases hc : g.1 p.1 < Dh ∧ g.1 p.2 < Dh
  swap
  · rw [if_neg hc]
    refine ⟨fun q hq => List.mem_append_left _ (h.sub q hq), h.deg, h.le, fun q hq hn => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact h.full q hq hn
    · rw [List.mem_singleton] at hq
      subst hq; omega
  rw [if_pos hc]
  have hne : p.1 ≠ p.2 := hlt.ne
  have hfresh : s(p.1, p.2) ∉ toE g.2 := by
    intro hm
    simp only [toE, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨q, hq, e⟩ := hm
    have hqd := h.sub q hq
    rcases Sym2.eq_iff.1 e with ⟨a, b⟩ | ⟨a, b⟩
    · exact hp (by rwa [show p = q from Prod.ext a.symm b.symm])
    · have := hdone q hqd; omega
  have hmono : ∀ w, g.1 w ≤ Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2
      (g.1 p.2 + 1) w := by
    intro w
    by_cases h2 : w = p.2
    · subst h2; rw [Function.update_self]; omega
    rw [Function.update_of_ne h2]
    by_cases h1 : w = p.1
    · subst h1; rw [Function.update_self]; omega
    rw [Function.update_of_ne h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ (h.sub q hq)
    · exact List.mem_append_right _ hq
  · intro w
    show Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2 (g.1 p.2 + 1) w = _
    rw [show toE (g.2 ++ [p]) = insert s(p.1, p.2) (toE g.2) from toE_append _ _ _,
      card_filter_insert _ _ _ hfresh, ← h.deg w]
    by_cases h2 : w = p.2
    · subst h2; rw [Function.update_self, if_pos (Sym2.mem_mk_right _ _)]
    rw [Function.update_of_ne h2]
    by_cases h1 : w = p.1
    · subst h1; rw [Function.update_self, if_pos (Sym2.mem_mk_left _ _)]
    rw [Function.update_of_ne h1, if_neg (by rw [Sym2.mem_iff]; tauto), add_zero]
  · intro w
    show Function.update (Function.update g.1 p.1 (g.1 p.1 + 1)) p.2 (g.1 p.2 + 1) w ≤ Dh
    by_cases h2 : w = p.2
    · subst h2; rw [Function.update_self]; omega
    rw [Function.update_of_ne h2]
    by_cases h1 : w = p.1
    · subst h1; rw [Function.update_self]; omega
    rw [Function.update_of_ne h1]; exact h.le w
  · intro q hq hn
    simp only [List.mem_append, List.mem_singleton, not_or] at hq hn
    rcases hq with hq | hq
    · rcases h.full q hq hn.1 with a | a
      · exact Or.inl (a.trans (hmono _))
      · exact Or.inr (a.trans (hmono _))
    · exact absurd hq hn.2

lemma GI_fold (Dh : ℕ) (suf : List (ℕ × ℕ)) :
    ∀ done g, GI Dh done g → (done ++ suf).Nodup → (∀ q ∈ done ++ suf, q.1 < q.2) →
      GI Dh (done ++ suf) (suf.foldl (gstepG Dh) g) := by
  induction suf with
  | nil => intro done g h _ _; simpa using h
  | cons p suf ih =>
    intro done g h nd hlt
    have e : done ++ p :: suf = (done ++ [p]) ++ suf := by simp
    rw [e] at nd hlt ⊢
    refine ih _ _ (GI_step Dh done g p h ?_ (hlt p (by simp)) (fun q hq => hlt q (by simp [hq])))
      nd hlt
    intro hp
    have := (List.nodup_append.1 (List.nodup_append.1 nd).1).2.2 p hp p (by simp)
    exact this rfl

lemma greedy_GI (Dh : ℕ) (G : Graph) : GI Dh (lexEdges G) (greedy Dh (lexEdges G)) := by
  have h0 : GI Dh [] ((fun _ => 0), []) :=
    ⟨by simp, by simp [toE], by simp, by simp⟩
  have := GI_fold Dh (lexEdges G) [] _ h0 (by simpa using lexEdges_nodup G)
    (fun q hq => ((mem_lexEdges G q).1 (by simpa using hq)).1.2.2)
  simpa [greedy] using this

lemma toE_sub (G : Graph) (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p ∈ lexEdges G) :
    ∀ e ∈ toE l, e ∈ G.E := by
  intro e he
  simp only [toE, List.mem_toFinset, List.mem_map] at he
  obtain ⟨q, hq, rfl⟩ := he
  exact ((mem_lexEdges G q).1 (h q hq)).2

lemma we_E (G : Graph) (F : Finset (Sym2 ℕ)) (h : ∀ e ∈ F, e ∈ G.E) : (G.withEdges F).E = F :=
  Finset.filter_true_of_mem h

lemma Fg_rule (Dh : ℕ) : IsFallbackRule Dh (Fg Dh) := by
  intro G
  have hI := greedy_GI Dh G
  have hE : (Fg Dh G).E = toE (greedy Dh (lexEdges G)).2 := we_E _ _ (toE_sub G _ hI.sub)
  have hdeg : ∀ w, (Fg Dh G).deg w = (greedy Dh (lexEdges G)).1 w := by
    intro w; unfold Graph.deg; rw [hE, hI.deg w]
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · rw [hE]; exact fun e he => toE_sub G _ hI.sub e he
  · intro u _
    rw [hdeg]; exact_mod_cast hI.le u
  · intro e he hne
    rw [hE] at hne
    have key : ∀ a b : ℕ, a < b → s(a, b) = e → ∃ x ∈ e, (Dh : ℝ) < ((Fg Dh G).deg x : ℝ) + 1 := by
      intro a b hab hab'
      have hq : (a, b) ∈ lexEdges G := by
        rw [mem_lexEdges]
        refine ⟨⟨?_, ?_, hab⟩, by rw [hab']; exact he⟩
        · exact G.edge_subset e he a (by rw [← hab']; exact Sym2.mem_mk_left _ _)
        · exact G.edge_subset e he b (by rw [← hab']; exact Sym2.mem_mk_right _ _)
      have hn : (a, b) ∉ (greedy Dh (lexEdges G)).2 := by
        intro h
        apply hne
        simp only [toE, List.mem_toFinset, List.mem_map]
        exact ⟨(a, b), h, hab'⟩
      rcases hI.full _ hq hn with h | h
      · refine ⟨a, by rw [← hab']; exact Sym2.mem_mk_left _ _, ?_⟩
        rw [hdeg]
        have : (Dh : ℝ) ≤ ((greedy Dh (lexEdges G)).1 a : ℝ) := by exact_mod_cast h
        linarith
      · refine ⟨b, by rw [← hab']; exact Sym2.mem_mk_right _ _, ?_⟩
        rw [hdeg]
        have : (Dh : ℝ) ≤ ((greedy Dh (lexEdges G)).1 b : ℝ) := by exact_mod_cast h
        linarith
    have hl := G.loopless e he
    induction e with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hl
      rcases lt_or_gt_of_ne hl with h | h
      · exact key a b h rfl
      · exact key b a h Sym2.eq_swap

/-! ### Algorithm 5 against the noise-driven abstract algorithm -/

section corr
variable (D Dh : ℕ) (εt : ℝ) (V : Finset ℕ) (ν : ℕ → ℕ → ℝ × ℝ)

structure Rel (st : Alg5State) (σ : AS) (k : ℕ → ℕ) : Prop where
  c : ∀ w ∈ V, (st.det w).count = (σ.c w : ℝ)
  f : ∀ w ∈ V, (st.det w).flag = σ.f w
  s : ∀ w ∈ V, (st.det w).s = σ.s w
  ops : ∀ w ∈ V, (st.det w).ops + 1 = k w
  e : ∀ w ∈ V, σ.e w = (ν w 0).1
  H : st.H = toE σ.H
  bad : st.bad = σ.bad

lemma br_H (u a : ℕ) (b : Bool) (σ : AS) : (br D Dh u a b σ).H = σ.H := by
  unfold br; split <;> rfl

lemma br_a (u a : ℕ) (b : Bool) (σ : AS) : (br D Dh u a b σ).a = σ.a := by
  unfold br; split <;> rfl

lemma rel_apply (st : Alg5State) (σ : AS) (k : ℕ → ℕ) (h : Rel V ν st σ k) (u : ℕ) (hu : u ∈ V)
    (g : FFDetector → FFDetector) (a s' : ℕ) (b : Bool)
    (hops : (g (st.det u)).ops = (st.det u).ops + 1) (hs : (g (st.det u)).s = s')
    (hc : (g (st.det u)).count
      = if (st.det u).flag then (st.det u).count else (st.det u).count + a)
    (hf : (g (st.det u)).flag = if (st.det u).flag then true else b) :
    Rel V ν (st.apply D Dh u g)
      (br D Dh u a b { σ with s := Function.update σ.s u s' }) (bumpk k u) := by
  have hdet : ∀ w, (st.apply D Dh u g).det w = if w = u then g (st.det u) else st.det w := by
    intro w; unfold Alg5State.apply; simp only [Function.update_apply]
  have hbad : (st.apply D Dh u g).bad
      = (st.bad || badStep D Dh (st.det u).toDetector (g (st.det u)).toDetector) := rfl
  have hHst : (st.apply D Dh u g).H = st.H := rfl
  have hfu := h.f u hu
  have hcu := h.c u hu
  have hbk : ∀ w ∈ V, ((st.apply D Dh u g).det w).ops + 1 = bumpk k u w := by
    intro w hw
    rw [hdet]
    unfold bumpk
    by_cases e : w = u
    · subst e; rw [if_pos rfl, Function.update_self, hops, h.ops w hw]
    · rw [if_neg e, Function.update_of_ne e, h.ops w hw]
  have hss : ∀ w ∈ V, ((st.apply D Dh u g).det w).s = Function.update σ.s u s' w := by
    intro w hw
    rw [hdet]
    by_cases e : w = u
    · subst e; rw [if_pos rfl, Function.update_self, hs]
    · rw [if_neg e, Function.update_of_ne e, h.s w hw]
  by_cases hflag : σ.f u = true
  · have hbr : br D Dh u a b { σ with s := Function.update σ.s u s' }
        = { σ with s := Function.update σ.s u s' } := by
      unfold br; exact if_pos hflag
    rw [hbr]
    have hd : (st.det u).flag = true := hfu.trans hflag
    rw [hd] at hc hf
    simp only [if_true] at hc hf
    refine ⟨?_, ?_, hss, hbk, h.e, hHst.trans h.H, ?_⟩
    · intro w hw
      rw [hdet]
      by_cases e : w = u
      · subst e; rw [if_pos rfl, hc]; exact hcu
      · rw [if_neg e]; exact h.c w hw
    · intro w hw
      rw [hdet]
      by_cases e : w = u
      · subst e; rw [if_pos rfl, hf]; exact hflag.symm
      · rw [if_neg e]; exact h.f w hw
    · rw [hbad]
      have : badStep D Dh (st.det u).toDetector (g (st.det u)).toDetector = false := by
        simp [badStep, FFDetector.toDetector, hd, hf]
      rw [this, Bool.or_false]; exact h.bad
  · have hflag' : σ.f u = false := by simpa using hflag
    have hd : (st.det u).flag = false := hfu.trans hflag'
    rw [hd] at hc hf
    simp only [Bool.false_eq_true, if_false] at hc hf
    have hbr : br D Dh u a b { σ with s := Function.update σ.s u s' }
        = AS.mk σ.e (Function.update σ.c u (σ.c u + a)) (Function.update σ.f u b)
          (Function.update σ.s u s') σ.H σ.a
          (σ.bad || (b && decide (σ.c u + a < D)) || (!b && decide (Dh ≤ σ.c u + a))) := by
      unfold br; exact if_neg hflag
    rw [hbr]
    have hc' : (g (st.det u)).count = ((σ.c u + a : ℕ) : ℝ) := by
      rw [hc, hcu]; push_cast; ring
    refine ⟨?_, ?_, hss, hbk, h.e, hHst.trans h.H, ?_⟩
    · intro w hw
      rw [hdet]
      show _ = ((Function.update σ.c u (σ.c u + a) w : ℕ) : ℝ)
      by_cases e : w = u
      · subst e; rw [if_pos rfl, Function.update_self, hc']
      · rw [if_neg e, Function.update_of_ne e]; exact h.c w hw
    · intro w hw
      rw [hdet]
      show _ = Function.update σ.f u b w
      by_cases e : w = u
      · subst e; rw [if_pos rfl, Function.update_self, hf]
      · rw [if_neg e, Function.update_of_ne e]; exact h.f w hw
    · rw [hbad]
      show _ = (σ.bad || (b && decide (σ.c u + a < D)) || (!b && decide (Dh ≤ σ.c u + a)))
      have e1 : ((σ.c u + a : ℕ) : ℝ) < (D : ℝ) ↔ σ.c u + a < D := Nat.cast_lt
      have e2 : (Dh : ℝ) ≤ ((σ.c u + a : ℕ) : ℝ) ↔ Dh ≤ σ.c u + a := Nat.cast_le
      have : badStep D Dh (st.det u).toDetector (g (st.det u)).toDetector
          = ((b && decide (σ.c u + a < D)) || (!b && decide (Dh ≤ σ.c u + a))) := by
        simp only [badStep, FFDetector.toDetector, hd, hf, hc', true_and, e1, e2]
        cases b <;> simp
      rw [this, h.bad, Bool.or_assoc]

variable (hε : 0 < εt)
include hε

lemma rel_skip (st : Alg5State) (σ : AS) (k : ℕ → ℕ) (h : Rel V ν st σ k) (u : ℕ) (hu : u ∈ V)
    (r : ℕ) :
    Rel V ν (st.apply D Dh u (FFDetector.skipTo (((D : ℝ) + Dh) / 2) εt (ν u) r))
      (nstep D Dh (((D : ℝ) + Dh) / 2) εt (.skip u r) (ν u (k u)) σ) (bumpk k u) := by
  set d := st.det u with hd
  have hops : d.ops + 1 = k u := h.ops u hu
  have hs : d.s = σ.s u := h.s u hu
  have hp : (laplace (4 / εt) {x | ((D : ℝ) + Dh) / 2 + (ν u 0).1 < d.count + x}).toReal
      = p0val (((D : ℝ) + Dh) / 2) εt (σ.e u) (σ.c u) := by
    rw [h.e u hu, show d.count = (σ.c u : ℝ) from h.c u hu, lap_p0 _ _ _ hε,
      ENNReal.toReal_ofReal]
    · rfl
    · exact (p0val_mem (((D : ℝ) + Dh) / 2) εt (ν u 0).1 hε (σ.c u)).1.le
  refine rel_apply D Dh V ν st σ k h u hu _ 0 r _ ?_ ?_ ?_ ?_
  all_goals rw [← hd]
  all_goals unfold FFDetector.skipTo
  all_goals dsimp only
  · split <;> rfl
  · split <;> rfl
  · split <;> simp
  · by_cases hc : d.flag = false ∧ d.s < r
    · rw [if_pos hc]
      simp only [hc.1, Bool.false_eq_true, if_false]
      unfold skipC
      rw [hp, hops, ← hs]
      have : 0 < r - d.s := by omega
      simp [this]
    · rw [if_neg hc]
      by_cases hfl : d.flag = true
      · simp [hfl]
      · have hfl' : d.flag = false := by simpa using hfl
        have : r - σ.s u = 0 := by
          rw [← hs]
          have : ¬ d.s < r := fun h' => hc ⟨hfl', h'⟩
          omega
        simp [hfl', skipC, this]

omit hε in
lemma rel_proc (st : Alg5State) (σ : AS) (k : ℕ → ℕ) (h : Rel V ν st σ k) (u : ℕ) (hu : u ∈ V) :
    Rel V ν (st.apply D Dh u (FFDetector.process (((D : ℝ) + Dh) / 2) (ν u) ((aval σ : ℕ) : ℝ)))
      (nstepP D Dh (((D : ℝ) + Dh) / 2) u (ν u (k u)) σ) (bumpk k u) := by
  set d := st.det u with hd
  have hops : d.ops + 1 = k u := h.ops u hu
  have hs : d.s = σ.s u := h.s u hu
  refine rel_apply D Dh V ν st σ k h u hu _ (aval σ) (σ.s u + 1) _ ?_ ?_ ?_ ?_
  all_goals rw [← hd]
  all_goals unfold FFDetector.process
  all_goals dsimp only
  · split <;> rfl
  · split <;> simp [hs]
  · by_cases hfl : d.flag = false
    · simp [hfl]
    · have : d.flag = true := by simpa using hfl
      simp [this]
  · by_cases hfl : d.flag = false
    · rw [if_pos hfl]
      simp only [hfl, Bool.false_eq_true, if_false]
      unfold procC
      rw [hops, h.e u hu, show d.count = (σ.c u : ℝ) from h.c u hu, Nat.cast_add]
    · have : d.flag = true := by simpa using hfl
      simp [this]

lemma rel_edge (st : Alg5State) (σ : AS) (k : ℕ → ℕ) (h : Rel V ν st σ k) (u v : ℕ)
    (hu : u ∈ V) (hv : v ∈ V) (huv : u < v) (rest : List AOp) :
    ∃ σ' k', Rel V ν (alg5Step D Dh εt ν st (u, v)) σ' k' ∧
      nrun D Dh (((D : ℝ) + Dh) / 2) εt ν (edgeOps (u, v) ++ rest) k σ
        = nrun D Dh (((D : ℝ) + Dh) / 2) εt ν rest k' σ' ∧
      (∀ p ∈ σ'.H, p ∈ σ.H ∨ p = (u, v)) := by
  set τ := ((D : ℝ) + Dh) / 2 with hτ
  have e1 : piPos u v = v - 1 := by unfold piPos; rw [if_neg (by omega)]
  have e2 : piPos v u = u := by unfold piPos; rw [if_pos huv]
  have h1 := rel_skip D Dh εt V ν hε st σ k h u hu (v - 1)
  set σ1 := nstep D Dh τ εt (.skip u (v - 1)) (ν u (k u)) σ with hσ1
  set k1 := bumpk k u with hk1
  have h2 := rel_skip D Dh εt V ν hε _ σ1 k1 h1 v hv u
  set σ2 := nstep D Dh τ εt (.skip v u) (ν v (k1 v)) σ1 with hσ2
  set k2 := bumpk k1 v with hk2
  set st2 := (st.apply D Dh u (FFDetector.skipTo τ εt (ν u) (v - 1))).apply D Dh v
    (FFDetector.skipTo τ εt (ν v) u) with hst2
  have hadd : (!(st2.det u).flag && !(st2.det v).flag) = (pre u v σ2).a := by
    rw [h2.f u hu, h2.f v hv]; rfl
  set st3 : Alg5State := { st2 with
    H := if (pre u v σ2).a then insert s(u, v) st2.H else st2.H } with hst3
  have h3 : Rel V ν st3 (pre u v σ2) k2 := by
    refine ⟨h2.c, h2.f, h2.s, h2.ops, h2.e, ?_, h2.bad⟩
    show (if (pre u v σ2).a then insert s(u, v) st2.H else st2.H) = toE (pre u v σ2).H
    rw [h2.H]
    show _ = toE (if (!σ2.f u && !σ2.f v) then σ2.H ++ [(u, v)] else σ2.H)
    show (if (!σ2.f u && !σ2.f v) then _ else _) = _
    split
    · rw [toE_append]
    · rfl
  have h4 := rel_proc D Dh V ν st3 (pre u v σ2) k2 h3 u hu
  set σ4 := nstepP D Dh τ u (ν u (k2 u)) (pre u v σ2) with hσ4
  have h5 := rel_proc D Dh V ν _ σ4 (bumpk k2 u) h4 v hv
  have ha4 : aval σ4 = aval (pre u v σ2) := by
    unfold aval; rw [hσ4]; unfold nstepP; rw [br_a]
  rw [ha4] at h5
  have hstep : alg5Step D Dh εt ν st (u, v)
      = (st3.apply D Dh u (FFDetector.process τ (ν u) ((aval (pre u v σ2) : ℕ) : ℝ))).apply
          D Dh v (FFDetector.process τ (ν v) ((aval (pre u v σ2) : ℕ) : ℝ)) := by
    have ea : ((aval (pre u v σ2) : ℕ) : ℝ) = if (pre u v σ2).a then 1 else 0 := by
      unfold aval; split <;> simp
    rw [ea, hst3]
    unfold alg5Step
    simp only [e1, e2, ← hτ]
    rw [← hst2, hadd]
  refine ⟨_, _, hstep ▸ h5, rfl, ?_⟩
  intro p hp
  have H1 : σ1.H = σ.H := by rw [hσ1]; exact br_H _ _ _ _ _ _
  have H2 : σ2.H = σ.H := by rw [hσ2]; exact (br_H _ _ _ _ _ _).trans H1
  have H4 : σ4.H = (pre u v σ2).H := by rw [hσ4]; exact br_H _ _ _ _ _ _
  have hp' : p ∈ (pre u v σ2).H := by
    rw [← H4]
    have hp2 : p ∈ (nstepP D Dh τ v (ν v (bumpk k2 u v)) σ4).H := hp
    unfold nstepP at hp2
    rwa [br_H] at hp2
  change p ∈ (if (!σ2.f u && !σ2.f v) then σ2.H ++ [(u, v)] else σ2.H) at hp'
  split at hp'
  · rcases List.mem_append.1 hp' with h | h
    · exact Or.inl (H2 ▸ h)
    · exact Or.inr (List.mem_singleton.1 h)
  · exact Or.inl (H2 ▸ hp')

lemma rel_edges (L l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 < p.2)
    (hlL : ∀ p ∈ l, p ∈ L) (rest : List AOp) :
    ∀ st σ k, Rel V ν st σ k → (∀ p ∈ σ.H, p ∈ L) →
      ∃ σ' k', Rel V ν (l.foldl (alg5Step D Dh εt ν) st) σ' k' ∧
        nrun D Dh (((D : ℝ) + Dh) / 2) εt ν (l.flatMap edgeOps ++ rest) k σ
          = nrun D Dh (((D : ℝ) + Dh) / 2) εt ν rest k' σ' ∧ (∀ p ∈ σ'.H, p ∈ L) := by
  induction l with
  | nil => intro st σ k h hH; exact ⟨σ, k, h, rfl, hH⟩
  | cons p l ih =>
    intro st σ k h hH
    obtain ⟨a, b, c⟩ := hl p List.mem_cons_self
    obtain ⟨σ1, k1, h1, e1, H1⟩ := rel_edge D Dh εt V ν hε st σ k h p.1 p.2 a b c
      (l.flatMap edgeOps ++ rest)
    obtain ⟨σ2, k2, h2, e2, H2⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (fun q hq => hlL q (List.mem_cons_of_mem _ hq)) _ σ1 k1 h1 (fun q hq => by
        rcases H1 q hq with h | h
        · exact hH q h
        · exact h ▸ hlL p List.mem_cons_self)
    refine ⟨σ2, k2, h2, ?_, H2⟩
    rw [List.flatMap_cons, List.append_assoc]
    exact e1.trans e2

lemma rel_fin (n : ℕ) (vs : List ℕ) (hvs : ∀ u ∈ vs, u ∈ V) :
    ∀ st σ k, Rel V ν st σ k →
      ∃ σ' k', Rel V ν (vs.foldl (fun s u => s.apply D Dh u
          (FFDetector.skipTo (((D : ℝ) + Dh) / 2) εt (ν u) n)) st) σ' k' ∧
        nrun D Dh (((D : ℝ) + Dh) / 2) εt ν (vs.map fun u => AOp.skip u n) k σ = σ' ∧
        σ'.H = σ.H := by
  induction vs with
  | nil => intro st σ k h; exact ⟨σ, k, h, rfl, rfl⟩
  | cons u vs ih =>
    intro st σ k h
    have h1 := rel_skip D Dh εt V ν hε st σ k h u (hvs u List.mem_cons_self) n
    obtain ⟨σ2, k2, h2, e2, H2⟩ := ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) _ _ _ h1
    exact ⟨σ2, k2, h2, e2, H2.trans (br_H _ _ _ _ _ _)⟩

omit hε in
lemma nrun_eta (τ ε : ℝ) (rest : List AOp) (vs : List ℕ) (nd : vs.Nodup) :
    ∀ (σ : AS) (k : ℕ → ℕ), (∀ u ∈ vs, k u = 0) →
      ∃ σ' k', nrun D Dh τ ε ν (vs.map AOp.eta ++ rest) k σ = nrun D Dh τ ε ν rest k' σ' ∧
        (∀ w, k' w = if w ∈ vs then 1 else k w) ∧
        (∀ w, σ'.e w = if w ∈ vs then (ν w 0).1 else σ.e w) ∧
        (∀ w, σ'.s w = if w ∈ vs then 1 else σ.s w) ∧
        σ'.c = σ.c ∧ σ'.f = σ.f ∧ σ'.H = σ.H ∧ σ'.bad = σ.bad := by
  induction vs with
  | nil => intro σ k _; exact ⟨σ, k, rfl, by simp, by simp, by simp, rfl, rfl, rfl, rfl⟩
  | cons u vs ih =>
    intro σ k hk
    rw [List.nodup_cons] at nd
    have hk0 := hk u List.mem_cons_self
    obtain ⟨σ', k', e, hk', he, hs, hc, hf, hH, hb⟩ :=
      ih nd.2 (setEta u (ν u 0).1 σ) (bumpk k u) (fun w hw => by
        have : w ≠ u := fun h => nd.1 (h ▸ hw)
        unfold bumpk
        rw [Function.update_of_ne this]
        exact hk w (List.mem_cons_of_mem _ hw))
    refine ⟨σ', k', ?_, ?_, ?_, ?_, hc, hf, hH, hb⟩
    · rw [← e]
      show nrun D Dh τ ε ν (vs.map AOp.eta ++ rest) (bumpk k u)
        (setEta u (ν u (k u)).1 σ) = _
      rw [hk0]
    · intro w
      rw [hk']
      unfold bumpk
      by_cases hw : w = u
      · subst hw; rw [if_neg nd.1, Function.update_self, hk0, if_pos List.mem_cons_self]
      · rw [Function.update_of_ne hw]; simp [hw]
    · intro w
      rw [he]
      show (if w ∈ vs then _ else Function.update σ.e u (ν u 0).1 w) = _
      by_cases hw : w = u
      · subst hw; rw [if_neg nd.1, Function.update_self, if_pos List.mem_cons_self]
      · rw [Function.update_of_ne hw]; simp [hw]
    · intro w
      rw [hs]
      show (if w ∈ vs then _ else Function.update σ.s u 1 w) = _
      by_cases hw : w = u
      · subst hw; rw [if_neg nd.1, Function.update_self, if_pos List.mem_cons_self]
      · rw [Function.update_of_ne hw]; simp [hw]

end corr

lemma sort_Icc (n : ℕ) : (Finset.Icc 1 n).sort (· ≤ ·) = List.range' 1 n := by
  have h : (List.range' 1 n).toFinset = Finset.Icc 1 n := by
    ext w
    rw [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
    omega
  rw [← h]
  exact (List.toFinset_sort (· ≤ ·) List.nodup_range').2 List.pairwise_le_range'

/-- Algorithm 5 is the noise-driven abstract algorithm. -/
lemma alg5_eq (D Dh n : ℕ) (εt : ℝ) (hε : 0 < εt) (F : Graph → Graph) (G : Graph)
    (hV : G.V = Finset.Icc 1 n) (ν : ℕ → ℕ → ℝ × ℝ) :
    let σ := nrun D Dh (((D : ℝ) + Dh) / 2) εt ν (aops n (lexEdges G)) (fun _ => 0) AS.init
    (∀ p ∈ σ.H, p ∈ lexEdges G) ∧
    alg5Out D Dh εt F G ν = if σ.bad then F G else G.withEdges (toE σ.H) := by
  intro σ
  have hmem : ∀ w, w ∈ List.range' 1 n ↔ w ∈ G.V := by
    intro w; rw [hV, List.mem_range'_1, Finset.mem_Icc]; omega
  obtain ⟨σ0, k0, e0, hk, he, hs, hc, hf, hH, hb⟩ :=
    nrun_eta D Dh ν (((D : ℝ) + Dh) / 2) εt
      ((lexEdges G).flatMap edgeOps ++ (List.range' 1 n).map fun u => AOp.skip u n)
      (List.range' 1 n) List.nodup_range' AS.init (fun _ => 0) (fun _ _ => rfl)
  have h0 : Rel G.V ν Alg5State.init σ0 k0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w _; rw [hc]; simp [Alg5State.init, FFDetector.init, AS.init]
    · intro w _; rw [hf]; rfl
    · intro w hw; rw [hs, if_pos ((hmem w).2 hw)]; rfl
    · intro w hw; rw [hk, if_pos ((hmem w).2 hw)]; rfl
    · intro w hw; rw [he, if_pos ((hmem w).2 hw)]
    · rw [hH]; rfl
    · rw [hb]; rfl
  obtain ⟨σ1, k1, h1, e1, H1⟩ := rel_edges D Dh εt G.V ν hε (lexEdges G) (lexEdges G)
    (fun p hp => ((mem_lexEdges G p).1 hp).1) (fun _ h => h)
    ((List.range' 1 n).map fun u => AOp.skip u n) _ σ0 k0 h0 (by rw [hH]; simp [AS.init])
  obtain ⟨σ2, k2, h2, e2, H2⟩ := rel_fin D Dh εt G.V ν hε n (List.range' 1 n)
    (fun w hw => (hmem w).1 hw) _ σ1 k1 h1
  have hσ : σ = σ2 := by
    show nrun _ _ _ _ _ (aops n (lexEdges G)) _ _ = _
    unfold aops
    rw [e0, e1, e2]
  rw [hσ]
  refine ⟨H2 ▸ H1, ?_⟩
  have hsort : G.V.sort (· ≤ ·) = List.range' 1 n := by rw [hV, sort_Icc]
  have hcard : G.V.card = n := by rw [hV, Nat.card_Icc]; omega
  unfold alg5Out
  simp only [hsort, hcard]
  rw [h2.bad, h2.H]

/-! ### The operation list fits the noise space -/

def foldk (os : List AOp) (k : ℕ → ℕ) : ℕ → ℕ := os.foldl (fun k o => bumpk k o.vtx) k

lemma WF_append (a b : List AOp) : ∀ k, WF a k → WF b (foldk a k) → WF (a ++ b) k := by
  induction a with
  | nil => intro k _ h; exact h
  | cons o a ih => intro k h h'; exact ⟨h.1, ih _ h.2 h'⟩

lemma foldk_apply (os : List AOp) : ∀ k u, foldk os k u = k u + cnt u os := by
  induction os with
  | nil => intros; rfl
  | cons o os ih =>
    intro k u
    show foldk os (bumpk k o.vtx) u = _
    rw [ih, cnt_cons]
    unfold bumpk
    by_cases h : o.vtx = u
    · subst h; rw [Function.update_self, if_pos rfl]; omega
    · rw [Function.update_of_ne (Ne.symm h), if_neg h]; omega

lemma WF_eta (vs : List ℕ) (nd : vs.Nodup) : ∀ k : ℕ → ℕ, (∀ u ∈ vs, k u = 0) →
    WF (vs.map AOp.eta) k := by
  induction vs with
  | nil => intros; trivial
  | cons u vs ih =>
    intro k hk
    rw [List.nodup_cons] at nd
    refine ⟨⟨fun _ => rfl, fun _ => hk u List.mem_cons_self⟩, ih nd.2 _ (fun w hw => ?_)⟩
    have : w ≠ u := fun h => nd.1 (h ▸ hw)
    show Function.update k u (k u + 1) w = 0
    rw [Function.update_of_ne this]
    exact hk w (List.mem_cons_of_mem _ hw)

lemma WF_rest (os : List AOp) : ∀ k : ℕ → ℕ, (∀ o ∈ os, o.isEta = false ∧ k o.vtx ≠ 0) →
    WF os k := by
  induction os with
  | nil => intros; trivial
  | cons o os ih =>
    intro k h
    obtain ⟨h1, h2⟩ := h o List.mem_cons_self
    refine ⟨⟨fun h' => absurd h' h2, fun h' => by rw [h1] at h'; simp at h'⟩, ih _ (fun a ha => ?_)⟩
    obtain ⟨a1, a2⟩ := h a (List.mem_cons_of_mem _ ha)
    refine ⟨a1, ?_⟩
    show Function.update k o.vtx (k o.vtx + 1) a.vtx ≠ 0
    rw [Function.update_apply]; split <;> omega

lemma rest_ops (n : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) :
    ∀ o ∈ l.flatMap edgeOps ++ (List.range' 1 n).map (fun u => AOp.skip u n),
      o.isEta = false ∧ o.vtx ∈ Finset.Icc 1 n := by
  intro o ho
  rcases List.mem_append.1 ho with ho | ho
  · obtain ⟨p, hp, ho⟩ := List.mem_flatMap.1 ho
    obtain ⟨a, b, c⟩ := hl p hp
    simp only [edgeOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, Finset.mem_Icc.2 (by simp only [AOp.vtx]; omega)⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ho
    rw [List.mem_range'_1] at hu
    exact ⟨rfl, Finset.mem_Icc.2 (by simp only [AOp.vtx]; omega)⟩

lemma cnt_eta (u : ℕ) (vs : List ℕ) : cnt u (vs.map AOp.eta) = vs.count u := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    rw [List.map_cons, cnt_cons, ih, List.count_cons]
    simp only [AOp.vtx, beq_iff_eq]
    by_cases h : w = u <;> simp [h]

lemma cnt_skip (u n : ℕ) (vs : List ℕ) :
    cnt u (vs.map fun w => AOp.skip w n) = vs.count u := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    rw [List.map_cons, cnt_cons, ih, List.count_cons]
    simp only [AOp.vtx, beq_iff_eq]
    by_cases h : w = u <;> simp [h]

lemma cnt_edges (u : ℕ) (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p.1 < p.2) :
    cnt u (l.flatMap edgeOps)
      = 2 * (l.filter fun p => decide (p.1 = u ∨ p.2 = u)).length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    unfold cnt at ih' ⊢
    rw [List.flatMap_cons, List.countP_append, ih', List.filter_cons]
    by_cases h1 : p.1 = u
    · have h2 : ¬ p.2 = u := by omega
      simp [edgeOps, AOp.vtx, h1, h2, List.countP_cons]; omega
    · by_cases h2 : p.2 = u
      · simp [edgeOps, AOp.vtx, h1, h2, List.countP_cons]; omega
      · simp [edgeOps, AOp.vtx, h1, h2, List.countP_cons]

lemma deg_le (n u : ℕ) (hu : u ∈ Finset.Icc 1 n) (l : List (ℕ × ℕ)) (nd : l.Nodup)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) :
    (l.filter fun p => decide (p.1 = u ∨ p.2 = u)).length ≤ n - 1 := by
  set t := l.filter fun p => decide (p.1 = u ∨ p.2 = u) with ht
  have hmem : ∀ p ∈ t, p ∈ l ∧ (p.1 = u ∨ p.2 = u) := by
    intro p hp
    rw [ht, List.mem_filter, decide_eq_true_eq] at hp
    exact hp
  have ndm : (t.map fun p => if p.1 = u then p.2 else p.1).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb e => ?_) (nd.filter _)
    obtain ⟨a1, a2⟩ := hmem a ha
    obtain ⟨b1, b2⟩ := hmem b hb
    have := hl a a1
    have := hl b b1
    refine Prod.ext ?_ ?_ <;> split_ifs at e <;> omega
  have hsub : (t.map fun p => if p.1 = u then p.2 else p.1).toFinset
      ⊆ (Finset.Icc 1 n).erase u := by
    intro w hw
    rw [List.mem_toFinset, List.mem_map] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    obtain ⟨a1, a2⟩ := hmem p hp
    have := hl p a1
    rw [Finset.mem_erase, Finset.mem_Icc]
    split_ifs <;> omega
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup ndm, List.length_map, Finset.card_erase_of_mem hu,
    Nat.card_Icc] at this
  omega

lemma aops_fits (n : ℕ) (l : List (ℕ × ℕ)) (nd : l.Nodup)
    (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) :
    Fits (Finset.Icc 1 n) (2 * n + 1) (aops n l) (fun _ => 0) ∧ WF (aops n l) (fun _ => 0) := by
  have hr : ∀ w, w ∈ List.range' 1 n ↔ w ∈ Finset.Icc 1 n := by
    intro w; rw [List.mem_range'_1, Finset.mem_Icc]; omega
  refine ⟨⟨fun o ho => ?_, fun u hu => ?_⟩, ?_⟩
  · unfold aops at ho
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ho
      exact (hr u).1 hu
    · exact (rest_ops n l hl o ho).2
  · have c1 : (List.range' 1 n).count u = 1 :=
      List.count_eq_one_of_mem List.nodup_range' ((hr u).2 hu)
    have h1 : cnt u (aops n l) = cnt u ((List.range' 1 n).map AOp.eta)
        + (cnt u (l.flatMap edgeOps)
          + cnt u ((List.range' 1 n).map fun w => AOp.skip w n)) := by
      unfold aops cnt
      rw [List.countP_append, List.countP_append]
    rw [h1, cnt_eta, cnt_skip, c1, cnt_edges u l (fun p hp => (hl p hp).2.1)]
    have d1 := deg_le n u hu l nd hl
    have d2 := (Finset.mem_Icc.1 hu)
    show 0 + _ ≤ _
    omega
  · unfold aops
    refine WF_append _ _ _ (WF_eta _ List.nodup_range' _ (fun _ _ => rfl))
      (WF_rest _ _ (fun o ho => ?_))
    obtain ⟨a, b⟩ := rest_ops n l hl o ho
    refine ⟨a, ?_⟩
    rw [foldk_apply, cnt_eta]
    have : 0 < (List.range' 1 n).count o.vtx := List.count_pos_iff.2 ((hr _).2 b)
    omega

/-! ### The two laws -/

/-- The output of the abstract algorithm as a program output. -/
def outO (Dh : ℕ) (l : List (ℕ × ℕ)) (σ : AS) : EdgeOutput := some (outE Dh l σ)

lemma meas_outO (Dh : ℕ) (l : List (ℕ × ℕ)) : Measurable (outO Dh l) := by
  have : Measurable (fun p : List (ℕ × ℕ) × Bool =>
      (show EdgeOutput from some (if p.2 then toE (greedy Dh l).2 else toE p.1))) :=
    measurable_of_countable _
  exact this.comp (m_H.prodMk m_bad)

lemma law_eq (D Dh n : ℕ) (εt : ℝ) (hε : 0 < εt) (G : Graph) (hV : G.V = Finset.Icc 1 n) :
    tapeLaw.map (fun t => outO Dh (lexEdges G)
        (trun D Dh (((D : ℝ) + Dh) / 2) εt t (aops n (lexEdges G)) 0 AS.init))
      = (alg5Law D Dh εt (Fg Dh) G).map edgeOutput := by
  set l := lexEdges G with hldef
  set τ := ((D : ℝ) + Dh) / 2 with hτ
  have hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n := by
    intro p hp
    obtain ⟨⟨a, b, c⟩, _⟩ := (mem_lexEdges G p).1 hp
    rw [hV, Finset.mem_Icc] at a b
    omega
  obtain ⟨hfits, hwf⟩ := aops_fits n l (lexEdges_nodup G) hl
  rw [← hV] at hfits
  have hcard : G.V.card = n := by rw [hV, Nat.card_Icc]; omega
  -- the tape side is measurable
  have htm : Measurable (fun t => trun D Dh τ εt t (aops n l) 0 AS.init) := by
    set N := (aops n l).length with hN
    have hm : ∀ z ∈ tops D Dh τ εt N (aops n l) 0 (by omega), OpMeas z := by
      intro z hz
      obtain ⟨_, o, e⟩ := tops_mem D Dh τ εt N (aops n l) 0 (by omega) z hz
      unfold OpMeas
      rw [e]
      exact (m_tstep D Dh τ εt o).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have := (run_meas _ hm (fun _ => AS.init) measurable_const).comp (tape_map N).measurable
    have e : (fun t => trun D Dh τ εt t (aops n l) 0 AS.init)
        = (fun ω => run (tops D Dh τ εt N (aops n l) 0 (by omega)) AS.init ω) ∘
          (fun (t : ℕ → unitInterval) (_ : Unit) (i : Fin N) => t i) := by
      funext t
      exact (tops_run D Dh τ εt N t (aops n l) 0 (by omega) AS.init).symm
    rw [e]; exact this
  have hom := meas_outO Dh l
  refine Measure.ext fun A hA => ?_
  set φ : AS → ℝ≥0∞ := fun σ => A.indicator 1 (outO Dh l σ) with hφdef
  have hφ : Measurable φ := (measurable_const.indicator hA).comp hom
  have law : ∀ {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω) (g : Ω → AS), Measurable g →
      m.map (fun ω => outO Dh l (g ω)) A = ∫⁻ ω, φ (g ω) ∂m := by
    intro Ω _ m g hg
    have hfm : Measurable (fun ω => outO Dh l (g ω)) := hom.comp hg
    rw [Measure.map_apply hfm hA, ← lintegral_indicator_one (hfm hA)]
    refine lintegral_congr fun ω => ?_
    rfl
  have L : tapeLaw.map (fun t => outO Dh l (trun D Dh τ εt t (aops n l) 0 AS.init)) A
      = Kt D Dh τ εt (aops n l) φ AS.init := by
    rw [law _ _ htm]
    exact tape_side D Dh τ εt φ hφ (aops n l) AS.init
  rw [L]
  have hM : 0 < 2 * n + 1 := by omega
  have hnoise : noise5Law εt G.V
      = Measure.pi fun _ : ↥G.V => Measure.pi fun c : Fin (2 * G.V.card + 1) => μN εt c := rfl
  have houtG : ∀ ω : ℕ → ℕ → ℝ × ℝ,
      edgeOutput (alg5Out D Dh εt (Fg Dh) G ω)
        = outO Dh l (nrun D Dh τ εt ω (aops n l) (fun _ => 0) AS.init) := by
    intro ω
    obtain ⟨hsub, e⟩ := alg5_eq D Dh n εt hε (Fg Dh) G hV ω
    rw [← hldef, ← hτ] at hsub e
    rw [e]
    unfold edgeOutput outO outE
    congr 1
    split
    · exact we_E _ _ (toE_sub G _ (greedy_GI Dh G).sub)
    · exact we_E _ _ (toE_sub G _ hsub)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hV0 : G.V = ∅ := by rw [hV, hn]; rfl
    have hl0 : l = [] := by
      rw [hldef]; simp [lexEdges, lexPairs, hV0]
    have hops : aops n l = [] := by rw [hl0, hn]; rfl
    have hprob : IsProbabilityMeasure (noise5Law εt G.V) := by
      have : ∀ c : Fin (2 * G.V.card + 1), IsProbabilityMeasure (μN εt c) :=
        fun c => μN_prob εt hε c
      rw [hnoise]; infer_instance
    have hconst : (fun ν : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ =>
        alg5Out D Dh εt (Fg Dh) G (extendNoise5 ν))
        = fun _ => alg5Out D Dh εt (Fg Dh) G (fun _ _ => (0, 0)) := by
      funext ν
      have : extendNoise5 ν = fun _ _ => (0, 0) := by
        funext u c
        unfold extendNoise5
        rw [dif_neg (by rw [hV0]; simp)]
      rw [this]
    unfold alg5Law
    rw [hconst, Measure.map_const, measure_univ, one_smul,
      Measure.map_dirac' (measurable_from_top), Measure.dirac_apply' _ hA, houtG, hops]
    rfl
  have u0 : ↥G.V := ⟨1, by rw [hV, Finset.mem_Icc]; omega⟩
  have hfits' : Fits G.V (2 * G.V.card + 1) (aops n l) (fun _ => 0) := by rw [hcard]; exact hfits
  have hM' : 0 < 2 * G.V.card + 1 := by omega
  have hrun : ∀ ω : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ,
      edgeOutput (alg5Out D Dh εt (Fg Dh) G (extendNoise5 ω))
        = outO Dh l (run (nops D Dh τ εt u0 hM' (aops n l) (fun _ => 0)) AS.init ω) := by
    intro ω
    rw [houtG]
    congr 1
    refine (nops_run D Dh τ εt u0 hM' (aops n l) (extendNoise5 ω) ω (fun u hu j hj => ?_)
      _ _ hfits').symm
    unfold extendNoise5 cd
    rw [dif_pos hu, dif_pos hj, dif_pos hu, dif_pos hj]
  have hrm := nrun_meas D Dh τ εt u0 hM' (aops n l) AS.init (fun _ => 0) hfits'
  have halg : Measurable (fun ω : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ =>
      alg5Out D Dh εt (Fg Dh) G (extendNoise5 ω)) := by
    have hg : Measurable (fun p : List (ℕ × ℕ) × Bool =>
        if p.2 then Fg Dh G else G.withEdges (toE p.1)) := measurable_of_countable _
    have e : (fun ω : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ =>
          alg5Out D Dh εt (Fg Dh) G (extendNoise5 ω))
        = (fun σ : AS => if σ.bad then Fg Dh G else G.withEdges (toE σ.H)) ∘
          (fun ω => run (nops D Dh τ εt u0 hM' (aops n l) (fun _ => 0)) AS.init ω) := by
      funext ω
      obtain ⟨_, e⟩ := alg5_eq D Dh n εt hε (Fg Dh) G hV (extendNoise5 ω)
      rw [← hldef, ← hτ] at e
      rw [e, Function.comp_apply]
      rw [nops_run D Dh τ εt u0 hM' (aops n l) (extendNoise5 ω) ω (fun u hu j hj => by
        unfold extendNoise5 cd
        rw [dif_pos hu, dif_pos hj, dif_pos hu, dif_pos hj]) _ _ hfits']
    rw [e]
    exact (hg.comp (m_H.prodMk m_bad)).comp hrm
  have heo : Measurable edgeOutput := measurable_from_top
  unfold alg5Law
  rw [Measure.map_map heo halg]
  have e : edgeOutput ∘ (fun ω : ↥G.V → Fin (2 * G.V.card + 1) → ℝ × ℝ =>
        alg5Out D Dh εt (Fg Dh) G (extendNoise5 ω))
      = fun ω => outO Dh l (run (nops D Dh τ εt u0 hM' (aops n l) (fun _ => 0)) AS.init ω) := by
    funext ω; exact hrun ω
  rw [e, law _ _ hrm, hnoise,
    noise_side D Dh τ εt u0 hM' hε φ hφ (aops n l) AS.init (fun _ => 0) hfits']
  exact Kt_eq_Kn D Dh τ εt hε φ hφ (aops n l) _ _ hwf

/-! ### The theorem -/

def okI : Instr → Prop
  | .core (.const _ value) => ∃ q : ℚ, value = (q : ℝ)
  | .core .accept => False
  | .core .reject => False
  | _ => True

def Ok (l : List Instr) : Prop := ∀ op ∈ l, okI op

lemma Ok_nil : Ok [] := fun _ h => absurd h List.not_mem_nil
lemma Ok_cons {a : Instr} {l : List Instr} (h : okI a) (h' : Ok l) : Ok (a :: l) :=
  List.forall_mem_cons.2 ⟨h, h'⟩
lemma Ok_append {a b : List Instr} (h : Ok a) (h' : Ok b) : Ok (a ++ b) :=
  List.forall_mem_append.2 ⟨h, h'⟩

lemma Ok_gblock (pc : ℕ) : Ok (gblock pc) := by
  unfold gblock
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_skipB (pc : ℕ) : Ok (skipB pc) := by
  unfold skipB
  refine Ok_append ?_ (Ok_gblock _)
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_procBk (pc : ℕ) : Ok (procBk pc) := by
  unfold procBk
  refine Ok_append ?_ (Ok_gblock _)
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_etaB (pc : ℕ) : Ok (etaB pc) := by
  unfold etaB
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_addBk (pc : ℕ) : Ok (addBk pc) := by
  unfold addBk
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_greedyBody (pc : ℕ) : Ok (greedyBody pc) := by
  unfold greedyBody
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma Ok_one {a : Instr} (h : okI a) : Ok [a] := Ok_cons h Ok_nil

lemma Ok_two {a b : Instr} (h : okI a) (h' : okI b) : Ok [a, b] := Ok_cons h (Ok_one h')

lemma Ok_prologue : Ok prologue := by
  unfold prologue
  refine Ok_cons trivial (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial
    (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial (Ok_cons trivial
    (Ok_cons ⟨1, by simp⟩ (Ok_cons ⟨1 / 2, by simp⟩ (Ok_cons trivial (Ok_cons trivial
    (Ok_cons trivial (Ok_cons ⟨4, by simp⟩ (Ok_cons trivial (Ok_cons ⟨2, by simp⟩ ?_))))))))))))))))
  repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)

lemma admissible_prog : Admissible prog := by
  have key : Ok prog := by
    unfold prog
    refine Ok_append Ok_prologue (Ok_append ?_ (Ok_append (Ok_one trivial)
      (Ok_append ?_ (Ok_append (Ok_one trivial) (Ok_append ?_ (Ok_append ?_
      (Ok_append ?_ (Ok_one trivial))))))))
    · unfold etaLoop
      exact Ok_append (Ok_one trivial) (Ok_append (Ok_etaB _) (Ok_two trivial trivial))
    · unfold edgeLoop edgeBody
      refine Ok_append (Ok_one trivial) (Ok_append (Ok_append ?_ (Ok_append (Ok_skipB _)
        (Ok_append (Ok_two trivial trivial) (Ok_append (Ok_skipB _) (Ok_append (Ok_addBk _)
        (Ok_append (Ok_one trivial) (Ok_append (Ok_procBk _)
        (Ok_append (Ok_one trivial) (Ok_procBk _))))))))) (Ok_two trivial trivial))
      repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)
    · unfold finLoop finBody
      exact Ok_append (Ok_one trivial) (Ok_append (Ok_append (Ok_two trivial trivial)
        (Ok_skipB _)) (Ok_two trivial trivial))
    · repeat' (first | exact Ok_nil | refine Ok_cons trivial ?_)
    · unfold greedyLoop
      exact Ok_append (Ok_one trivial) (Ok_append (Ok_greedyBody _) (Ok_two trivial trivial))
  intro op hop
  have h := key op hop
  cases op with
  | core i =>
    cases i with
    | const d v => exact h
    | accept => exact h
    | reject => exact h
    | _ => trivial
  | _ => trivial

lemma final_of (P : Program) (s0 : State) (tape : ℕ → unitInterval) (m : ℕ)
    (h : (NodeStableProj.Main.run P tape s0 m).halted = true) :
    finalState P s0 tape = some (NodeStableProj.Main.run P tape s0 m) := by
  classical
  have hex : ∃ t, (NodeStableProj.Main.run P tape s0 t).halted = true := ⟨m, h⟩
  unfold finalState
  rw [dif_pos hex]
  congr 1
  have hstut : ∀ a b, (NodeStableProj.Main.run P tape s0 a).halted = true →
      NodeStableProj.Main.run P tape s0 (b + a) = NodeStableProj.Main.run P tape s0 a := by
    intro a b ha
    unfold NodeStableProj.Main.run at ha ⊢
    rw [Function.iterate_add_apply]
    have fix : ∀ st : State, st.halted = true → step P tape st = st := by
      intro st hst; unfold step; rw [if_pos hst]
    exact Function.iterate_fixed (fix _ ha) b
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≤ m := Nat.find_le h
  have := hstut _ (m - Nat.find hex) h1
  rw [Nat.sub_add_cancel h2] at this
  exact this.symm

theorem chk_lemma_B_1_sorted_program :
    ∃ P : Program, Admissible P ∧
      (∀ (n : ℕ) (G : Graph) (D Dhat : ℕ) (εt : ℝ) (vs : List ℕ),
        G.V = Finset.Icc 1 n → 0 < D → D < Dhat → 0 < εt → IsEncoding G vs (lexEdges G) →
        ∃ F : Graph → Graph, IsFallbackRule Dhat F ∧
          projectionProgramLaw P D Dhat εt vs (lexEdges G) =
            (alg5Law D Dhat εt F G).map edgeOutput) ∧
      ∃ C : ℝ, ∀ (n : ℕ) (G : Graph) (D Dhat : ℕ) (εt : ℝ) (vs : List ℕ),
        G.V = Finset.Icc 1 n → 0 < D → D < Dhat → 0 < εt → IsEncoding G vs (lexEdges G) →
        2 ≤ n → 2 ≤ G.E.card →
        HaltsWithin P (projectionInit D Dhat εt vs (lexEdges G)) (C * (n + G.E.card)) := by
  have facts : ∀ (n : ℕ) (G : Graph) (vs : List ℕ), G.V = Finset.Icc 1 n →
      IsEncoding G vs (lexEdges G) → vs.length = n ∧
        (∀ p ∈ lexEdges G, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n) ∧
        (lexEdges G).length = G.E.card := by
    intro n G vs hV ⟨nd, hvs, nde, he⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← List.toFinset_card_of_nodup nd, hvs, hV, Nat.card_Icc]; omega
    · intro p hp
      obtain ⟨⟨a, b, c⟩, _⟩ := (mem_lexEdges G p).1 hp
      rw [hV, Finset.mem_Icc] at a b
      omega
    · rw [← he, List.toFinset_card_of_nodup nde, List.length_map]
  refine ⟨prog, admissible_prog, ?_, 250, ?_⟩
  · intro n G D Dh εt vs hV _ _ hε henc
    obtain ⟨hvs, hl, _⟩ := facts n G vs hV henc
    refine ⟨Fg Dh, Fg_rule Dh, ?_⟩
    rw [← law_eq D Dh n εt hε G hV]
    unfold projectionProgramLaw
    congr 1
    funext tape
    obtain ⟨m, _, hh, hd⟩ := run_prog D Dh n εt vs (lexEdges G) hvs hl tape
    have := final_of prog (projectionInit D Dh εt vs (lexEdges G)) tape m hh
    rw [this]
    show some (decodeProjection _) = some _
    exact congrArg some hd
  · intro n G D Dh εt vs hV _ _ _ henc hn hm tape
    obtain ⟨hvs, hl, hlen⟩ := facts n G vs hV henc
    obtain ⟨m, hm', hh, _⟩ := run_prog D Dh n εt vs (lexEdges G) hvs hl tape
    refine ⟨m, ?_, hh⟩
    rw [hlen] at hm'
    have h1 : m ≤ 250 * (n + G.E.card) := by omega
    exact_mod_cast h1

end NodeStableProj.Dev.Prog
end

theorem solution : type_of% @NodeStableProj.Dev.Prog.chk_lemma_B_1_sorted_program := @NodeStableProj.Dev.Prog.chk_lemma_B_1_sorted_program
