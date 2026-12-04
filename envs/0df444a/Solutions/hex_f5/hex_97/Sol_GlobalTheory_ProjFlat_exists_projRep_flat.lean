-- Prove2me | solution 1 for GlobalTheory.ProjFlat.exists_projRep_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:05:19.862254+00:00
-- url     : https://prove2.me/submissions/3307763c-75be-4a97-a331-072f4fa1c7b7

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFla
import Theorems.hex_94.hex_04.Thm_GlobalTheory_ProjFlat_finitePresentation_chart
import Theorems.hex_3a.hex_19.Thm_GlobalTheory_ProjFlat_flat_chart
import Theorems.hex_8b.hex_c3.Thm_GlobalTheory_ProjFlat_of_baseRingHom
import Theorems.hex_ec.hex_c1.Thm_GlobalTheory_ProjFlat_chart_spec
import Theorems.hex_77.hex_d1.Thm_GlobalTheory_ProjFlat_projRep_emb
import Theorems.hex_54.hex_5b.Thm_GlobalTheory_ProjFlat_iSup_chart_emb
import Theorems.hex_19.hex_97.Thm_GlobalTheory_ProjFlat_projRep_empty
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ProjFlat
open MvPolynomial TopologicalSpace GlobalTheory.ProjSpace GlobalTheory.ProjQuot GlobalTheory.QCoh.Qcqs
namespace GlobalTheory.ProjFlat
theorem _root_.solution : ∀ (R σ : Type) [CommRing R] [Finite σ] (I : Ideal (MvPolynomial σ R)) (d : ℕ), (∀ F ∈ I, ∀ e, MvPolynomial.homogeneousComponent e F ∈ I) → ∃ (Z : Scheme.{0}) (s : Z ⟶ Sp R) (M : LB Z) (th : σ → M.Sec), (Nonempty σ → IsProjOver s) ∧ ProjRep I s M th ∧ (I.FG → LocallyOfFinitePresentation s) ∧ ((∀ e ≥ d, Module.Flat R (↥(MvPolynomial.homogeneousSubmodule σ R e) ⧸ (I.restrictScalars R).comap (MvPolynomial.homogeneousSubmodule σ R e).subtype)) → Flat s) := by
  intro R σ _ _ I d hI
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · exact ⟨_, _, _, _, fun h => (not_nonempty_iff.2 hσ h).elim, projRep_empty I, fun _ => inferInstance,
      fun _ => inferInstance⟩
  have := Fintype.ofFinite σ
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card σ = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let e := Fintype.equivFinOfCardEq hn
  let U : σ → (formIdeal (numbered e I)).subscheme.affineOpens := fun i =>
    ⟨emb e I ⁻¹ᵁ chart R n (e i), (isAffineOpen_chart R n (e i)).preimage _⟩
  refine ⟨_, _, _, _, fun _ => ⟨n, emb e I, inferInstance, rfl⟩, projRep_emb e I hI,
    fun h => of_baseRingHom (Q := RingHom.FinitePresentation) _ U (iSup_chart_emb e I) fun i => ?_,
    fun h => of_baseRingHom (Q := RingHom.Flat) _ U (iSup_chart_emb e I) fun i => ?_⟩
  · letI := (baseRingHom (emb e I ≫ PSpace.str R n) (emb e I ⁻¹ᵁ chart R n (e i))).hom.toAlgebra
    obtain ⟨r, hi, hr, H⟩ := chart_spec e I i
    exact finitePresentation_chart hi hr hI H h
  · letI := (baseRingHom (emb e I ≫ PSpace.str R n) (emb e I ⁻¹ᵁ chart R n (e i))).hom.toAlgebra
    obtain ⟨r, hi, hr, H⟩ := chart_spec e I i
    exact flat_chart hi hr H d h
end GlobalTheory.ProjFlat
