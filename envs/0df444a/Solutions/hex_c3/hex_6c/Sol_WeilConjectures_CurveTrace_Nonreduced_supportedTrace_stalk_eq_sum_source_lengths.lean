-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.supportedTrace_stalk_eq_sum_source_lengths
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:29:18.306875+00:00
-- url     : https://prove2.me/submissions/b958dbd4-e3e8-4bb7-8be3-ed9b55f31f72

import Mathlib
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy
import Theorems.hex_61.hex_3f.Thm_WeilConjectures_Etale_TraceFlat_supportedWeightedStalkTrace_eq_sum
import Theorems.hex_18.hex_0d.Thm_WeilConjectures_CurveTrace_Nonreduced_fibreWeight_eq_geometric_stalk_length

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.supportedTrace_stalk_eq_sum_source_lengths`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite


namespace WeilConjectures.Etale.TraceFlat

variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]

local notation "S" => (smallEtalePullback (j ≫ p) ⋙ shriek j) ⋙ smallEtalePushforward p

variable (F : SmallEtaleAbelianSheaf Y)

set_option backward.isDefEq.respectTransparency.types false in

theorem supportedTrace_stalk {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((supportedTrace j p).app F) =
      supportedWeightedStalkTrace j p s F := by
  let pt := Scheme.pointSmallEtale s
  let τ := (supportedTrace j p).app F
  let α := (supportedToAmbient j p).app F
  apply pt.presheafFiber_hom_ext
  intro V x
  ext a
  have hτ := pt.toPresheafFiber_naturality_apply τ.hom V x a
  have hα := pt.toPresheafFiber_naturality_apply α.hom V x a
  exact hτ.trans (((exists_supportedTraceSection j p F V a).choose_spec K s x).trans
    (congrArg (fun z ↦ weightedStalkTrace p s F (fibreWeight p s) z) hα.symm))

end WeilConjectures.Etale.TraceFlat
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.CurveTrace.Nonreduced

private def ambientFibrePoint {U P S : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ S)
    {K : Type} [Field K] (s : Spec (.of K) ⟶ S) (t : FibPt (j ≫ p) s) :
    FibPt p s :=
  ⟨t.val ≫ j, by rw [Category.assoc, t.property]⟩

private def activeFibreEquiv {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    {K : Type} [Field K] (s : Spec (.of K) ⟶ S) :
    FibPt (j ≫ p) s ≃ {u : FibPt p s // u.val default ∈ Set.range j} where
  toFun t := ⟨ambientFibrePoint j p s t, ⟨t.val default, rfl⟩⟩
  invFun u :=
    let e : Set.range u.val.val ⊆ Set.range j := by
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x default]
      exact u.property
    let f := IsOpenImmersion.lift j u.val.val e
    ⟨f, by rw [← Category.assoc, IsOpenImmersion.lift_fac, u.val.property]⟩
  left_inv t := by
    apply Subtype.ext
    apply (cancel_mono j).mp
    exact IsOpenImmersion.lift_fac _ _ _
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    exact IsOpenImmersion.lift_fac _ _ _

private theorem open_model_fibreWeight_eq_length {U P S : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ S) [IsFinite p]
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) (t : FibPt (j ≫ p) s) :
    let Z := pullback (j ≫ p) s
    let a := (geometricLift (j ≫ p) s t ≫ (pullbackSymmetry s (j ≫ p)).hom) default
    fibreWeight p s (ambientFibrePoint j p s t) =
      (Module.length (Z.presheaf.stalk a) (Z.presheaf.stalk a)).toNat := by
  let Z := pullback (j ≫ p) s
  let T := pullback p s
  let b : Z ⟶ T := pullback.lift (pullback.fst (j ≫ p) s ≫ j) (pullback.snd (j ≫ p) s)
    (by rw [Category.assoc, pullback.condition])
  have hb₁ : b ≫ pullback.fst p s = pullback.fst (j ≫ p) s ≫ j := pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd p s = pullback.snd (j ≫ p) s := pullback.lift_snd _ _ _
  have sq : IsPullback b (pullback.fst (j ≫ p) s) (pullback.fst p s) j :=
    IsPullback.of_right (h₁₂ := pullback.snd p s) (h₂₂ := p) (v₁₃ := s)
      (by rw [hb₂]; exact (IsPullback.of_hasPullback (j ≫ p) s).flip) hb₁
      (IsPullback.of_hasPullback p s).flip
  have : IsOpenImmersion b := MorphismProperty.of_isPullback sq.flip inferInstance
  let t' := ambientFibrePoint j p s t
  let u := geometricLift (j ≫ p) s t ≫ (pullbackSymmetry s (j ≫ p)).hom
  let v := geometricLift p s t' ≫ (pullbackSymmetry s p).hom
  have e : u ≫ b = v := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hb₁, u, v, pullbackSymmetry_hom_comp_fst_assoc,
        pullbackSymmetry_hom_comp_fst, geometricLift_snd]
      rw [← Category.assoc, geometricLift_snd]
      rfl
    · simp only [Category.assoc, hb₂, u, v, pullbackSymmetry_hom_comp_snd,
        geometricLift, pullback.lift_fst]
  let a := u default
  have hp : b a = v default := congrArg (fun m : Spec (.of K) ⟶ T => m default) e
  have hh := fibreWeight_eq_geometric_stalk_length p s t'
  change fibreWeight p s t' = (Module.length (Z.presheaf.stalk a) (Z.presheaf.stalk a)).toNat
  change fibreWeight p s t' =
    (Module.length (T.presheaf.stalk (v default)) (T.presheaf.stalk (v default))).toNat at hh
  rw [← hp] at hh
  have iso := (asIso (b.stalkMap a)).commRingCatIsoToRingEquiv
  have hl : Module.length (T.presheaf.stalk (b a)) (T.presheaf.stalk (b a)) =
      Module.length (Z.presheaf.stalk a) (Z.presheaf.stalk a) := by
    rw [Module.length_eq_height, Module.length_eq_height]
    simpa only [OrderIso.map_top] using (Order.height_orderIso iso.idealComapOrderIso
      (⊤ : Ideal (Z.presheaf.stalk a)))
  exact hh.trans (congrArg ENat.toNat hl)

/-- On stalks, the supported trace sums over the fibre with the lengths of the local rings -/
theorem _root_.solution {U P S : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ S) [IsFinite p] [Flat (j ≫ p)]
    [LocallyOfFinitePresentation (j ≫ p)] {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ S) (F : SmallEtaleAbelianSheaf S) :
    (Scheme.pointSmallEtale s).sheafFiber.map ((supportedTrace j p).app F) =
      ∑ᶠ t : FibPt (j ≫ p) s,
        let Z := pullback (j ≫ p) s
        let a := (geometricLift (j ≫ p) s t ≫ (pullbackSymmetry s (j ≫ p)).hom) default
        (Module.length (Z.presheaf.stalk a) (Z.presheaf.stalk a)).toNat •
          supportedStalkComponent j p s F ⟨t.val ≫ j, by rw [Category.assoc, t.property]⟩ := by
  classical
  let E := activeFibreEquiv j p s
  let : Finite (FibPt p s) := fibPt_finite
  let : Fintype (FibPt p s) := Fintype.ofFinite _
  let S₀ := {u : FibPt p s // u.val default ∈ Set.range j}
  let : Fintype S₀ := inferInstanceAs (Fintype {u : FibPt p s // u.val default ∈ Set.range j})
  let : Fintype (FibPt (j ≫ p) s) := Fintype.ofEquiv S₀ E.symm
  rw [supportedTrace_stalk, supportedWeightedStalkTrace_eq_sum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  let k := fun u : FibPt p s => fibreWeight p s u • supportedStalkComponent j p s F u
  calc
    (∑ u : FibPt p s, k u) = ∑ u : S₀, k u.val := by
      let pred := fun u : FibPt p s => u.val default ∈ Set.range j
      change (∑ u : FibPt p s, k u) = ∑ u : {x // pred x}, k u.val
      have hzero (u : {x // ¬ pred x}) : k u.val = 0 := by
        change fibreWeight p s u.val • supportedStalkComponent j p s F u.val = 0
        rw [supportedStalkComponent_offOpen j p s F u.val u.property, nsmul_zero]
      have hsum := Fintype.sum_subtype_add_sum_subtype pred k
      rw [Finset.sum_eq_zero (fun u _ => hzero u), add_zero] at hsum
      exact hsum.symm
    _ = ∑ t : FibPt (j ≫ p) s, k ((E t).val) := (Equiv.sum_comp E (fun u => k u.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      let Z := pullback (j ≫ p) s
      let a := (geometricLift (j ≫ p) s t ≫ (pullbackSymmetry s (j ≫ p)).hom) default
      let κ := supportedStalkComponent j p s F (ambientFibrePoint j p s t)
      change fibreWeight p s (ambientFibrePoint j p s t) • κ =
        (Module.length (Z.presheaf.stalk a) (Z.presheaf.stalk a)).toNat • κ
      exact congrArg (fun n : ℕ => n • κ) (open_model_fibreWeight_eq_length j p s t)

end WeilConjectures.CurveTrace.Nonreduced
end

end
