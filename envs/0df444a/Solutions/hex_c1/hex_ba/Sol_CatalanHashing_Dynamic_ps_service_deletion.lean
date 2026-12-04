-- Prove2me | solution 1 for CatalanHashing.Dynamic.ps_service_deletion
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:57:24.035859+00:00
-- url     : https://prove2.me/submissions/e7db4f6e-8632-4cd5-b9eb-0c977478402e

import Theorems.hex_05.hex_8b.Thm_CatalanHashing_Dynamic_ps_wall_occupation
import Theorems.hex_fe.hex_da.Thm_CatalanHashing_Dynamic_ps_tagged_arrival

open MeasureTheory CatalanHashing.Dynamic CatalanHashing.Dynamic.FairSojourn
open scoped ENNReal Classical
universe u

private theorem measurable_canonical (m : ℕ) [NeZero m] : Measurable (canonical m) := by
  apply measurable_to_countable'
  intro j
  have hf : Measurable fun u : unitInterval => min ⌊(m : ℝ) * (u : ℝ)⌋₊ (m-1) := by fun_prop
  convert hf (measurableSet_singleton j.val) using 1
  ext u
  exact Fin.ext_iff

section Schedule
open FairSojourn
variable {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
private abbrev MR (Ω : Type*) [MeasurableSpace Ω] := {f : Ω → ℝ // Measurable f}
private def evalTags (xs : List (ι × MR Ω)) (w : Ω) : List (ι × ℝ) :=
  xs.map fun p => (p.1, p.2.val w)

private theorem mif {p : Ω → Prop} [DecidablePred p] {f g : Ω → β}
    (hf : Measurable f) (hs : MeasurableSet {w | p w}) (hg : Measurable g) :
    Measurable fun w => if p w then f w else g w := hf.ite hs hg

private theorem advance_m (fs : List (MR Ω)) (v d : MR Ω) :
    Measurable fun w => advance (v.val w) (d.val w) (fs.map fun f => f.val w) := by
  classical
  induction fs generalizing v d with
  | nil => exact v.property
  | cons f fs ih =>
    let k : ℝ := fs.length + 1
    let t : MR Ω := ⟨fun w => k * (f.val w - v.val w), measurable_const.mul (f.2.sub v.2)⟩
    have h := (mif (v.2.add (d.2.div_const k)) (measurableSet_le d.2 t.2)
      (ih f ⟨fun w => d.val w - t.val w, d.2.sub t.2⟩))
    simpa [advance, k, t] using mif (ih v d) (measurableSet_le f.2 v.2) h

private theorem insert_m (x : ι) (f : MR Ω) (xs : List (ι × MR Ω))
    (G : Ω → List (ι × ℝ) → β)
    (hg : ∀ ys : List (ι × MR Ω), Measurable fun w => G w (evalTags ys w)) :
    Measurable fun w => G w ((evalTags xs w).orderedInsert
      (fun a b : ι × ℝ => a.2 ≤ b.2) (x, f.val w)) := by
  classical
  induction xs generalizing G with
  | nil => exact hg [(x,f)]
  | cons p ps ih =>
    have htail := ih (fun w l => G w ((p.1,p.2.val w)::l))
      (fun ys => hg (p::ys))
    have both := mif (hg ((x,f)::p::ps)) (measurableSet_le f.2 p.2.property) htail
    convert both using 1
    funext w
    simp only [evalTags, List.map_cons, List.orderedInsert]
    split_ifs <;> rfl

private theorem fold_tags_m (len : ι → ℕ) (arr : ι → MR Ω) (order : List ι)
    (time v : MR Ω) (tags : List (ι × MR Ω)) (G : Ω → List (ι × ℝ) → β)
    (hg : ∀ l : List (ι × MR Ω), Measurable fun w => G w (evalTags l w)) :
    Measurable fun w => G w ((order.foldl (admitJob len (fun x => (arr x).val w))
      (⟨time.val w, v.val w, evalTags tags w⟩ : Clock ι)).finishes) := by
  induction order generalizing time v tags with
  | nil => exact hg tags
  | cons x xs ih =>
    let d : MR Ω := ⟨fun w => (arr x).val w - time.val w, (arr x).2.sub time.2⟩
    let fs := tags.map Prod.snd
    let nv : MR Ω := ⟨_, advance_m fs v d⟩
    let f : MR Ω := ⟨fun w => nv.val w + len x, nv.2.add measurable_const⟩
    have step := insert_m x f tags (fun w l => G w ((xs.foldl
      (admitJob len (fun y => (arr y).val w))
      (⟨(arr x).val w,nv.val w,l⟩ : Clock ι)).finishes))
      (fun ys => ih (arr x) nv ys)
    simpa [admitJob, evalTags, fs, f, nv, d, List.map_map, Function.comp_def] using step

end Schedule
set_option maxHeartbeats 1600000 in
private theorem tags_observe {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m] (len : ι → ℕ)
    {β : Type*} [MeasurableSpace β] (f : List (ι × ℝ) → β) (hf : ∀ l : List (ι × MR (ι → unitInterval)), Measurable fun h => f (evalTags l h)) :
    Measurable fun h : ι → unitInterval => f (finishTags m len h) := by
  let C := ι → Fin m
  let B := ι → ι → Bool
  let homes (h : ι → unitInterval) : C := fun z => canonical m (h z)
  have hc : Measurable homes := measurable_pi_lambda _ (fun z =>
    (measurable_canonical m).comp (measurable_pi_apply z))
  let arr (x : ι) (h : ι → unitInterval) :=
    FairSojourn.arrival (FairSojourn.lapStart m len (homes h)) (h x)
  have ha (x : ι) : Measurable (arr x) :=
    ((measurable_of_finite (fun c : C => (cdist (FairSojourn.lapStart m len c) (c x) : ℝ))).comp hc).add
      ((measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply x))).fract)
  let cmp (h : ι → unitInterval) : B := fun x y => decide (arr x h ≤ arr y h)
  have hb : Measurable cmp := by
    apply measurable_pi_lambda
    intro x
    apply measurable_pi_lambda
    intro y
    have e (p : Prop) [Decidable p] : (if p then true else false) = decide p := by by_cases hp : p <;> simp [hp]
    simpa only [cmp, e] using (measurable_const (a := true)).ite
      (measurableSet_le (ha x) (ha y)) (measurable_const (a := false))
  let run (p : (ι → unitInterval) × B) :=
    let order := (Finset.univ : Finset ι).toList.mergeSort p.2
    let tags := (order.foldl (FairSojourn.admitJob len (fun y => arr y p.1))
      (⟨0,0,[]⟩ : FairSojourn.Clock ι)).finishes
    f tags
  have branch (cmp' : B) : Measurable (fun h : ι → unitInterval => run (h,cmp')) := by
    dsimp only [run]
    exact fold_tags_m len (fun x => ⟨arr x, ha x⟩) ((Finset.univ : Finset ι).toList.mergeSort cmp') ⟨fun _ => 0,measurable_const⟩ ⟨fun _ => 0,measurable_const⟩ []
      (fun _ l => f l) hf
  have hr : Measurable run := measurable_from_prod_countable_left branch
  change Measurable fun h : ι → unitInterval => run (h,cmp h)
  exact hr.comp (measurable_id.prodMk hb)

private theorem active_meas {Ω ι : Type*} [MeasurableSpace Ω] (len : ι → ℕ) (tags : List (ι × MR Ω))
    (level : MR Ω) : Measurable fun w => activeCount len (evalTags tags w) (level.val w) := by
  induction tags with
  | nil => exact measurable_const
  | cons p ps ih =>
    have hs := (measurableSet_le (p.2.2.sub_const (len p.1 : ℝ)) level.2).inter (measurableSet_lt level.2 p.2.2)
    have hh := mif (p := fun w => p.2.val w - len p.1 ≤ level.val w ∧ level.val w < p.2.val w) (ih.add_const 1) hs ih
    simpa [evalTags,activeCount,List.filter_cons,apply_ite List.length] using hh

private theorem service_meas {Ω ι : Type*} [MeasurableSpace Ω] (len : ι → ℕ) (tags : List (ι × MR Ω))
    (x : ι) (k : ℕ) : Measurable fun w => serviceTail len (evalTags tags w) x k := by
  have key (xs : List (ι × MR Ω)) : Measurable fun w => ((evalTags xs w).lookup x).getD 0 := by
    induction xs with
    | nil => exact measurable_const
    | cons p ps ih =>
      by_cases he : x = p.1
      · simpa [evalTags,List.lookup_cons,he] using p.2.2
      · have hb := beq_eq_false_iff_ne.mpr he
        simpa [evalTags,List.lookup_cons,hb] using ih
  let lift (p : ι × MR Ω) : ι × MR (Ω × unitInterval) := (p.1,⟨_,p.2.2.comp measurable_fst⟩)
  let t : MR (Ω × unitInterval) := ⟨fun p => ((evalTags tags p.1).lookup x).getD 0 - len x + p.2.val * len x,
    (((key tags).comp measurable_fst).sub_const _).add ((measurable_subtype_coe.comp measurable_snd).mul_const _)⟩
  have hm := active_meas len (tags.map lift) t
  have hs := measurableSet_lt (measurable_const (a := k)) hm
  have ind := mif (measurable_const (a := (1:ℝ≥0∞))) hs (measurable_const (a := 0))
  convert ind.lintegral_prod_right' (ν := (volume : Measure unitInterval)) using 1
  funext w
  apply lintegral_congr
  intro u
  dsimp only [serviceTail,t,lift,evalTags,List.map_map,Function.comp_def]
  simp only [List.map_map,Function.comp_def, Function.comp_apply]
  split <;> rename_i h1 <;> first | exact if_pos h1 | exact if_neg h1 | simp only [h1,if_true,if_false]

theorem solution (m : ℕ) [NeZero m] {ι : Type*} [Fintype ι]
    (len : ι → ℕ) (hlen : ∀ x, 1 ≤ len x) (room : (∑ x, len x) < m) (x : ι) (k : ℕ) :
    FairSojourn.meanServiceTail m len x (k+1) =
      ∑ y : {y : ι // y ≠ x}, ENNReal.ofReal ((len y.1 : ℝ) / m) *
        FairSojourn.meanServiceTail m (fun z : {z : ι // z ≠ x} => len z.1) y k := by
  let J := {i : ι // i ≠ x}
  let L : J → ℕ := fun i => len i.1
  have pos (i : J) := hlen i.1
  have room' : (∑ i, L i) < m := by
    have le : (∑ i : J, len i.1) ≤ ∑ i, len i := by
      rw [← Finset.subtype_univ (fun i : ι => i ≠ x), Finset.sum_subtype_eq_sum_filter len]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    exact le.trans_lt room
  let tail (i : J) (h : J → unitInterval) := serviceTail L (finishTags m L h) i k
  have meas (i : J) : Measurable (tail i) :=
    tags_observe m L (fun tags => serviceTail L tags i k) (fun l => service_meas L l i k)
  rw [ps_tagged_arrival m len hlen room x k]
  trans ∫⁻ h : J → unitInterval, ∑ i, ENNReal.ofReal ((L i : ℝ)/m) * tail i h ∂(Measure.pi fun _ => volume)
  · apply lintegral_congr
    intro h
    convert ps_wall_occupation m L pos room' h k using 1
    dsimp only [L,J]
    congr! 12 <;> apply Subsingleton.elim
  ·
      rw [lintegral_finsetSum _ (fun i _ => (meas i).const_mul _)]
      exact Finset.sum_congr rfl (fun i _ => lintegral_const_mul _ (meas i))
