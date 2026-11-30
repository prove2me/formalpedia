-- Prove2me | solution 1 for GlobalTheory.UTrans.StrongApprox.conj_mem_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:45:07.714083+00:00
-- url     : https://prove2.me/submissions/6671ce86-6873-47b7-bd0d-fbbfac6ef58b

import Mathlib
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermHyperbolic
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAnisotropicOrthogonalBasisHermitian
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimesStatement
import Definitions.hex_13.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidAdjustIntegralAwayStatement
import Definitions.hex_e9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitaryStatement
import Definitions.hex_0a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryEqQuasiReflectionMulTransvectionsStatement
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidNormalDetOneStatement
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StrongApproximation
import Theorems.hex_3c.hex_48.Thm_GlobalTheory_UTrans_StrongApprox_mem_scal
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_AdLat_Translate_fv_mem_hat
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_AdLat_hat_rational_points_and_approx
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UTrans GlobalTheory.AdLat
open scoped TensorProduct
open GlobalTheory GlobalTheory.UTrans GlobalTheory.UTrans.StrongApprox
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.UTrans.StrongApprox
theorem _root_.solution (c : E ≃ₐ[F] E) {L : Submodule (𝓞 E) (Fin n → E)} (hL : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤) (i : Fin n) {s : E}
    (hs : emb F s ∈ scal (hat F (L : Set (Fin n → E)))) :
    emb F (c s) ∈ scal (hat F (L : Set (Fin n → E))) := by
  have h1 := (hat_rational_points_and_approx F E n L hL hsp).1
  have hne : L ≠ ⊥ := by
    rintro rfl
    have : (Pi.single i 1 : Fin n → E) ∈ Submodule.span E
        (((⊥ : Submodule (𝓞 E) (Fin n → E)) : Set (Fin n → E))) := by rw [hsp]; trivial
    simp at this
  have hint : IsIntegral (𝓞 E) s := by
    refine isIntegral_of_smul_mem_submodule L hne hL s fun v hv => ?_
    rw [← h1, Translate.fv_smul]
    have := mem_scal.1 hs _ (Translate.fv_mem_hat hv)
    rwa [Matrix.smul_mulVec, Matrix.one_mulVec] at this
  have hz : IsIntegral ℤ s := isIntegral_trans s hint
  have hc : IsIntegral ℤ (c s) := hz.map c.toRingEquiv.toRingHom.toIntAlgHom
  rw [mem_scal]
  intro z hz
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  exact Translate.hat_smul_ring L ⟨c s, hc⟩ hz
end GlobalTheory.UTrans.StrongApprox
