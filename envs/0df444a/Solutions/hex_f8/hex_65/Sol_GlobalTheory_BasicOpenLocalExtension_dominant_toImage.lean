-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.dominant_toImage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:01:36.555154+00:00
-- url     : https://prove2.me/submissions/77a68182-819e-427d-9529-9e7d4ad23ecf

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
namespace GlobalTheory.BasicOpenLocalExtension
theorem _root_.solution {T P : Scheme.{0}} (φ : T ⟶ P) [QuasiCompact φ] :
    IsSchemeTheoreticallyDominant φ.toImage := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : P.affineOpens ↦ ⟨φ.imageι ⁻¹ᵁ U, U.2.preimage _⟩) ?_ fun U ↦ ?_⟩
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · rw [Scheme.Hom.ker_apply]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (φ.toImage_app_injective U)
end GlobalTheory.BasicOpenLocalExtension
