-- Prove2me | solution 1 for lintegral_posSimplex_comp_aggregate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:33.429382+00:00
-- url     : https://prove2.me/submissions/a2d5c262-c90b-4f40-9c4d-321e7dff47f1

module
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
public import Theorems.hex_0c.hex_76.Thm_lintegral_posSimplex_split_pred
public import Theorems.hex_92.hex_e1.Thm_lintegral_posSimplex_comp_aggregate_of_isEmpty
public import Theorems.hex_ab.hex_76.Thm_lintegral_posSimplex_comp_aggregate_of_unique
public import Theorems.hex_57.hex_c2.Thm_lintegral_posSimplex_comp_sum
public import Theorems.hex_fc.hex_63.Thm_measurableSet_posSimplex

section
open MeasureTheory
open scoped Classical
@[expose] public section
noncomputable section
private theorem measurable_lintegral_posSimplex_sub
    {δ : Type*} [Fintype δ] (r : ℝ)
    (F : ℝ → (δ → ℝ) → ENNReal) (hF : Measurable (Function.uncurry F)) :
    Measurable fun s => ∫⁻ z in posSimplex δ (r - s), F s z := by
  let T : Set (ℝ × (δ → ℝ)) := {q | q.2 ∈ posSimplex δ (r - q.1)}
  have hT : MeasurableSet T := by
    have hsum : Measurable (fun q : ℝ × (δ → ℝ) => q.1 + ∑ i, q.2 i) := by fun_prop
    have hraw := (MeasurableSet.iInter fun i => measurableSet_le
      (measurable_const : Measurable fun _ : ℝ × (δ → ℝ) => (0 : ℝ))
      ((measurable_pi_apply i).comp measurable_snd)).inter
        (measurableSet_le hsum
          (measurable_const : Measurable fun _ : ℝ × (δ → ℝ) => r))
    have h : MeasurableSet ({q : ℝ × (δ → ℝ) | ∀ i, 0 ≤ q.2 i} ∩
        {q | q.1 + ∑ i, q.2 i ≤ r}) := by
      convert hraw using 1
      ext q
      simp
    convert h using 1
    ext q
    simp only [T, posSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor <;> rintro ⟨h0, hs⟩ <;> exact ⟨h0, by linarith⟩
  have hI : Measurable (T.indicator (Function.uncurry F)) := hF.indicator hT
  change Measurable (Function.uncurry
    (fun s z => T.indicator (Function.uncurry F) (s, z))) at hI
  have heq : (fun s => ∫⁻ z in posSimplex δ (r - s), F s z) =
      fun s => ∫⁻ z, T.indicator (Function.uncurry F) (s, z) := by
    funext s
    rw [← lintegral_indicator (measurableSet_posSimplex δ (r - s))]
    apply lintegral_congr
    intro z
    simp only [T, Set.indicator_apply, Set.mem_ofPred_eq, Function.uncurry_apply_pair]
  rw [heq]
  exact hI.lintegral_prod_right
private theorem linearMap_piEquivPiSubtypeProd_eq
    {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (k : β) :
    let p : α → Prop := fun a => f a = k
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => ℝ) p
    let β' := {j : β // j ≠ k}
    let f' : {a : α // ¬p a} → β' := fun a => ⟨f a, a.property⟩
    let assemble : ℝ → (β' → ℝ) → (β → ℝ) := fun s z j =>
      if h : j = k then s else z ⟨j, h⟩
    ∀ q, FunOnFinite.linearMap ℝ ℝ f (e.symm q) =
      assemble (∑ i, q.1 i) (FunOnFinite.linearMap ℝ ℝ f' q.2) := by
  classical
  dsimp only
  intro q
  let _ : Fintype {a : α // f a = k} := Fintype.ofFinite _
  let _ : Fintype {a : α // ¬f a = k} := Fintype.ofFinite _
  funext j
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hj : j = k
  · subst j
    rw [dif_pos rfl]
    rw [Finset.sum_subtype (p := fun a => f a = k)
      (Finset.univ.filter fun a => f a = k) (by simp)]
    apply Finset.sum_congr rfl
    intro a _
    simp [a.property]
  · simp only [dif_neg hj]
    rw [FunOnFinite.linearMap_apply_apply]
    rw [Finset.sum_subtype (p := fun a => f a = j)
      (Finset.univ.filter fun a => f a = j) (by simp)]
    change (∑ a : {a : α // f a = j},
      (if h : f a = k then q.1 ⟨a, h⟩ else q.2 ⟨a, h⟩)) = _
    simp only [Subtype.ext_iff] at ⊢
    rw [Finset.sum_subtype (p := fun a : {a : α // ¬f a = k} => f a = j)
      (Finset.univ.filter fun a : {a : α // ¬f a = k} => f a = j) (by simp)]
    apply Fintype.sum_equiv
      { toFun := fun a => ⟨⟨a, fun h => hj (a.property.symm.trans h)⟩, a.property⟩
        invFun := fun a => ⟨a.1.1, a.property⟩
        left_inv := fun a => by ext; rfl
        right_inv := fun a => by ext; rfl }
    intro a
    have hne : ¬f a = k := fun h => hj (a.property.symm.trans h)
    rw [dif_neg hne]
    congr 1
private theorem posSimplexAggregateDensity_split
    {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (k : β) (s : ℝ) (z : {j : β // j ≠ k} → ℝ) :
    let p : α → Prop := fun a => f a = k
    let β' := {j : β // j ≠ k}
    let f' : {a : α // ¬p a} → β' := fun a => ⟨f a, a.property⟩
    let assemble : ℝ → (β' → ℝ) → (β → ℝ) := fun s z j =>
      if h : j = k then s else z ⟨j, h⟩
    posSimplexAggregateDensity f (assemble s z) =
      (ENNReal.ofReal s ^ (Fintype.card {a : α // p a} - 1) /
        (Nat.factorial (Fintype.card {a : α // p a} - 1) : ENNReal)) *
        posSimplexAggregateDensity f' z := by
  classical
  dsimp only
  unfold posSimplexAggregateDensity
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j : β =>
    ENNReal.ofReal (if h : j = k then s else z ⟨j, h⟩) ^
      (Fintype.card {i : α // f i = j} - 1) /
        (Nat.factorial (Fintype.card {i : α // f i = j} - 1) : ENNReal)) k]
  rw [dif_pos rfl]
  congr 1
  apply Fintype.prod_congr
  intro j
  let e : {i : α // f i = (j : β)} ≃
      {i : {a : α // ¬f a = k} //
        (⟨f i, i.property⟩ : {j : β // j ≠ k}) = j} :=
    { toFun := fun a => ⟨⟨a, fun h => j.property (a.property.symm.trans h)⟩,
        Subtype.ext a.property⟩
      invFun := fun a => ⟨a.1.1, congrArg Subtype.val a.property⟩
      left_inv := fun a => by ext; rfl
      right_inv := fun a => by ext; rfl }
  rw [dif_neg j.property]
  have hj : (⟨(j : β), j.property⟩ : {j : β // j ≠ k}) = j := Subtype.ext rfl
  rw [hj]
  apply congrArg (fun n : ℕ => ENNReal.ofReal (z j) ^ (n - 1) /
    (Nat.factorial (n - 1) : ENNReal))
  convert Fintype.card_congr e using 1
  congr 1
  apply Subsingleton.elim
end
end
end

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution
    {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Surjective f) (r : ℝ) (hr : 0 ≤ r)
    (g : (β → ℝ) → ENNReal) (hg : Measurable g) :
    ∫⁻ x in posSimplex α r, g (FunOnFinite.linearMap ℝ ℝ f x) =
      ∫⁻ z in posSimplex β r, g z * posSimplexAggregateDensity f z := by
  induction hcard : Fintype.card β using Nat.strong_induction_on generalizing α β r with
  | h n ih =>
      cases isEmpty_or_nonempty β with
      | inl _ => exact lintegral_posSimplex_comp_aggregate_of_isEmpty f hf r hr g hg
      | inr _ =>
          cases subsingleton_or_nontrivial β with
          | inl _ =>
              let _ : Unique β :=
                { default := Classical.choice inferInstance
                  uniq := fun _ => Subsingleton.elim _ _ }
              exact lintegral_posSimplex_comp_aggregate_of_unique f hf r hr g hg
          | inr _ =>
              classical
              let k : β := Classical.choice inferInstance
              let β' := {j : β // j ≠ k}
              let p : α → Prop := fun a => f a = k
              let f' : {a : α // ¬p a} → β' := fun a => ⟨f a, a.property⟩
              have hf' : Function.Surjective f' := by
                intro j
                obtain ⟨a, ha⟩ := hf j
                exact ⟨⟨a, fun hak => j.property (ha.symm.trans hak)⟩, Subtype.ext ha⟩
              have hcard' : Fintype.card β' < n := by
                rw [← hcard]
                rw [Fintype.card_subtype_compl (fun j : β => j = k),
                  Fintype.card_subtype_eq k]
                exact Nat.sub_lt (Fintype.card_pos) zero_lt_one
              let eα := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α => ℝ) p
              let assemble : ℝ → (β' → ℝ) → (β → ℝ) := fun s z j =>
                if h : j = k then s else z ⟨j, h⟩
              let G : ({a : α // p a} → ℝ) × ({a : α // ¬p a} → ℝ) → ENNReal :=
                fun q => g (assemble (∑ i, q.1 i)
                  (FunOnFinite.linearMap ℝ ℝ f' q.2))
              have hG : Measurable G := by
                apply hg.comp
                apply measurable_pi_lambda _
                intro j
                by_cases hj : j = k
                · subst j
                  simp only [assemble, dif_pos rfl]
                  fun_prop
                · simp only [assemble, dif_neg hj]
                  fun_prop
              have hsource :
                  (∫⁻ x in posSimplex α r,
                    g (FunOnFinite.linearMap ℝ ℝ f x)) =
                    ∫⁻ u in posSimplex {a : α // p a} r,
                      ∫⁻ v in posSimplex {a : α // ¬p a} (r - ∑ i, u i), G (u, v) := by
                calc
                  _ = ∫⁻ x in posSimplex α r, G (eα x) := by
                    apply setLIntegral_congr_fun (measurableSet_posSimplex α r)
                    intro x _
                    have ha := linearMap_piEquivPiSubtypeProd_eq f k (eα x)
                    dsimp only [G]
                    apply congrArg g
                    simpa only [p, eα, β', f', assemble, eα.symm_apply_apply] using ha
                  _ = _ := lintegral_posSimplex_split_pred p r G hG
              let H : ℝ → ENNReal := fun s =>
                ∫⁻ z in posSimplex β' (r - s),
                  g (assemble s z) * posSimplexAggregateDensity f' z
              have hpair : Measurable (Function.uncurry (fun (s : ℝ) (z : β' → ℝ) =>
                  g (assemble s z) * posSimplexAggregateDensity f' z)) := by
                apply Measurable.mul
                · apply hg.comp
                  apply measurable_pi_lambda _
                  intro j
                  by_cases hj : j = k
                  · subst j
                    simp only [assemble, dif_pos rfl]
                    fun_prop
                  · simp only [assemble, dif_neg hj]
                    fun_prop
                · unfold posSimplexAggregateDensity
                  fun_prop
              have hH : Measurable H := by
                exact measurable_lintegral_posSimplex_sub r _ hpair
              let A := {a : α // p a}
              let _ : Nonempty A := ⟨⟨Classical.choose (hf k), Classical.choose_spec (hf k)⟩⟩
              have hscalar :
                  (∫⁻ x in posSimplex α r,
                    g (FunOnFinite.linearMap ℝ ℝ f x)) =
                    ∫⁻ s in Set.Icc (0 : ℝ) r,
                      H s * (ENNReal.ofReal s ^ (Fintype.card A - 1) /
                        Nat.factorial (Fintype.card A - 1)) := by
                rw [hsource]
                calc
                  _ = ∫⁻ u in posSimplex A r, H (∑ i, u i) := by
                    apply setLIntegral_congr_fun (measurableSet_posSimplex A r)
                    intro u hu
                    have hrs : 0 ≤ r - ∑ i, u i := sub_nonneg.mpr hu.2
                    have hrec := ih (Fintype.card β') hcard' f' hf'
                      (r - ∑ i, u i) hrs (fun z => g (assemble (∑ i, u i) z))
                      (by
                        apply hg.comp
                        apply measurable_pi_lambda _
                        intro j
                        by_cases hj : j = k
                        · subst j
                          simp only [assemble, dif_pos rfl]
                          fun_prop
                        · simp only [assemble, dif_neg hj]
                          fun_prop)
                      rfl
                    simpa only [G, H] using hrec
                  _ = _ := lintegral_posSimplex_comp_sum r hr H hH
              let pβ : β → Prop := fun j => j = k
              let eβ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : β => ℝ) pβ
              let Aβ := {j : β // pβ j}
              let _ : Fintype Aβ := Subtype.fintype pβ
              let _ : Unique Aβ :=
                { default := ⟨k, rfl⟩
                  uniq := fun a => Subtype.ext a.property }
              have heβ (q : (Aβ → ℝ) × (β' → ℝ)) :
                  eβ.symm q = assemble (∑ i, q.1 i) q.2 := by
                funext j
                by_cases hj : j = k
                · subst j
                  change (if h : k = k then q.1 ⟨k, h⟩ else q.2 ⟨k, h⟩) = _
                  simp only [dif_pos rfl, assemble]
                  rw [Fintype.sum_unique]
                  congr 2
                · change (if h : j = k then q.1 ⟨j, h⟩ else q.2 ⟨j, h⟩) = _
                  simp only [dif_neg hj, assemble]
              let Gβ : (Aβ → ℝ) × (β' → ℝ) → ENNReal := fun q =>
                g (eβ.symm q) * posSimplexAggregateDensity f (eβ.symm q)
              have hGβ : Measurable Gβ := by
                apply Measurable.mul
                · exact hg.comp eβ.symm.measurable
                · unfold posSimplexAggregateDensity
                  fun_prop
              have htarget :
                  (∫⁻ z in posSimplex β r,
                    g z * posSimplexAggregateDensity f z) =
                    ∫⁻ s in Set.Icc (0 : ℝ) r,
                      H s * (ENNReal.ofReal s ^ (Fintype.card A - 1) /
                        Nat.factorial (Fintype.card A - 1)) := by
                calc
                  _ = ∫⁻ z in posSimplex β r, Gβ (eβ z) := by
                    apply setLIntegral_congr_fun (measurableSet_posSimplex β r)
                    intro z _
                    simp only [Gβ, eβ.symm_apply_apply]
                  _ = ∫⁻ u in posSimplex Aβ r,
                      ∫⁻ z in posSimplex β' (r - ∑ i, u i), Gβ (u, z) :=
                    lintegral_posSimplex_split_pred pβ r Gβ hGβ
                  _ = ∫⁻ u in posSimplex Aβ r,
                      H (∑ i, u i) *
                        (ENNReal.ofReal (∑ i, u i) ^ (Fintype.card A - 1) /
                          Nat.factorial (Fintype.card A - 1)) := by
                    apply setLIntegral_congr_fun (measurableSet_posSimplex Aβ r)
                    intro u _
                    change (∫⁻ z in posSimplex β' (r - ∑ i, u i), Gβ (u, z)) = _
                    calc
                      _ = ∫⁻ z in posSimplex β' (r - ∑ i, u i),
                          (g (assemble (∑ i, u i) z) *
                            posSimplexAggregateDensity f' z) *
                            (ENNReal.ofReal (∑ i, u i) ^ (Fintype.card A - 1) /
                              Nat.factorial (Fintype.card A - 1)) := by
                        apply setLIntegral_congr_fun (measurableSet_posSimplex β' _)
                        intro z _
                        change Gβ (u, z) = _
                        rw [show Gβ (u, z) = g (assemble (∑ i, u i) z) *
                            posSimplexAggregateDensity f (assemble (∑ i, u i) z) by
                          simp only [Gβ, heβ]]
                        rw [posSimplexAggregateDensity_split f k]
                        simp only [A]
                        ac_rfl
                      _ = H (∑ i, u i) *
                          (ENNReal.ofReal (∑ i, u i) ^ (Fintype.card A - 1) /
                            Nat.factorial (Fintype.card A - 1)) := by
                        apply lintegral_mul_const'
                        exact ENNReal.div_ne_top (by simp) (by positivity)
                  _ = _ := by
                    have hm : Measurable (fun s => H s *
                        (ENNReal.ofReal s ^ (Fintype.card A - 1) /
                          Nat.factorial (Fintype.card A - 1))) := by fun_prop
                    rw [lintegral_posSimplex_comp_sum r hr _ hm]
                    simp [Aβ, pβ]
              exact hscalar.trans htarget.symm
