-- Prove2me | solution 1 for UpperTheory.V.GradeZeroInterpolatingElement.ptAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:16.916403+00:00
-- url     : https://prove2.me/submissions/fb186f60-9c2c-4cbc-afa7-64e55294ab54

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SInternal
import Definitions.hex_64.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtActInternal
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_2a.hex_e9.Thm_UpperTheory_V_Alg_act_of_mem
import Theorems.hex_46.hex_83.Thm_UpperTheory_V_GradeZeroInterpolatingElement_sInternal
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
private theorem UpperTheory.V.GradeZeroInterpolatingElement.ptAct_internal {O R X : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup X]
    [DecidableEq X] (𝒜 : X → Submodule O R) [SetLike.GradedMonoid 𝒜] (h : iSupIndep 𝒜) :
    DirectSum.IsInternal fun j => (𝒜 j).comap (gradedSub 𝒜).val.toLinearMap := by
  set f := (gradedSub 𝒜).val.toLinearMap with hf
  have hinj : Function.Injective f := fun a b hab => Subtype.ext hab
  have hind : iSupIndep fun j => (𝒜 j).comap f := by
    intro i
    rw [disjoint_iff_inf_le]
    have h1 : (⨆ (j) (_ : j ≠ i), (𝒜 j).comap f) ≤ (⨆ (j) (_ : j ≠ i), 𝒜 j).comap f :=
      iSup₂_le fun j hj => Submodule.comap_mono (le_iSup₂ (f := fun j (_ : j ≠ i) => 𝒜 j) j hj)
    calc (𝒜 i).comap f ⊓ ⨆ (j) (_ : j ≠ i), (𝒜 j).comap f
        ≤ (𝒜 i).comap f ⊓ (⨆ (j) (_ : j ≠ i), 𝒜 j).comap f := inf_le_inf_left _ h1
      _ = (𝒜 i ⊓ ⨆ (j) (_ : j ≠ i), 𝒜 j).comap f := (Submodule.comap_inf _ _ _).symm
      _ = ⊥ := by rw [(h i).eq_bot, Submodule.comap_bot, LinearMap.ker_eq_bot.2 hinj]
      _ ≤ ⊥ := le_rfl
  have hr : LinearMap.range f = ⨆ j, 𝒜 j := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have htop : ⨆ j, (𝒜 j).comap f = ⊤ := by
    apply Submodule.map_injective_of_injective hinj
    rw [Submodule.map_iSup, Submodule.map_top]
    simp_rw [Submodule.map_comap_eq, hr]
    exact le_antisymm (iSup_le fun j => inf_le_left)
      (iSup_le fun j => le_trans (le_inf (le_iSup 𝒜 j) le_rfl) (le_iSup (fun k => (⨆ j, 𝒜 j) ⊓ 𝒜 k) j))
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨hind, htop⟩
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ M : Model D, ∀ (K : Type) [CommRing K] [Algebra c.O K] (ξ : M.SS →ₐ[c.O] K) (t : Kˣ × Kˣ), ∃ ξ' : M.SS →ₐ[c.O] K, (∀ g, M.rep ξ' g = tconj t (M.rep ξ g)) ∧ ∀ w (f : M.SS), f.1 ∈ M.sPart w → ξ' f = (wv t w : K) * ξ f := by
  intro Ω _ _ _ l _ c D hD M K _ _ ξ t
  let 𝒜' : ℤ × ℤ → Submodule c.O M.SS := fun j => (M.sPart j).comap M.SS.val.toLinearMap
  have hint : DirectSum.IsInternal 𝒜' := UpperTheory.V.GradeZeroInterpolatingElement.ptAct_internal M.sPart (sInternal D hD M).1
  letI hgm : SetLike.GradedMonoid 𝒜' :=
    { one_mem := by
        show ((1 : M.SS) : M.S) ∈ M.sPart 0
        exact SetLike.GradedOne.one_mem
      mul_mem := fun i j a b ha hb => by
        show ((a * b : M.SS) : M.S) ∈ M.sPart (i + j)
        exact SetLike.GradedMul.mul_mem ha hb }
  letI : DirectSum.Decomposition 𝒜' := hint.chooseDecomposition
  letI : GradedAlgebra 𝒜' := { hgm, (inferInstance : DirectSum.Decomposition 𝒜') with }
  have key : ∀ w (f : M.SS), f.1 ∈ M.sPart w →
      act 𝒜' (UpperTheory.V.GradeZeroInterpolatingElement.ptAct_chr t) ξ f = (wv t w : K) * ξ f :=
    fun w f hf => act_of_mem 𝒜' (UpperTheory.V.GradeZeroInterpolatingElement.ptAct_chr t) ξ (j := w) hf
  refine ⟨act 𝒜' (UpperTheory.V.GradeZeroInterpolatingElement.ptAct_chr t) ξ, fun g => ?_, key⟩
  ext i j
  show act 𝒜' (UpperTheory.V.GradeZeroInterpolatingElement.ptAct_chr t) ξ (M.ent g i j) = (wv t (wt i j) : K) * ξ (M.ent g i j)
  exact key _ _ (M.entry_mem g i j)
end UpperTheory.V.GradeZeroInterpolatingElement
