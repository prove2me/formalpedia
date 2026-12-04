-- Prove2me | solution 1 for GlobalTheory.PlaceIdem.single_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T12:20:19.220283+00:00
-- url     : https://prove2.me/submissions/0c9db0eb-36b7-426b-b9e6-0aa98402a32d

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Theorems.hex_a5.hex_ef.Thm_GlobalTheory_PlaceIdem_single_same
import Theorems.hex_a1.hex_47.Thm_GlobalTheory_PlaceIdem_single_ne
import Theorems.hex_75.hex_32.Thm_GlobalTheory_PlaceIdem_mul_ap
import Theorems.hex_3e.hex_71.Thm_GlobalTheory_PlaceIdem_val_inv_le_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceIdem
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.PlaceIdem
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {x : 𝓞 E} (hx : x ≠ 0) :
    (∀ Q, Valued.v ((singleV E P 1 * algebraMap E (Af E) ((x : E)⁻¹)) Q) ≤ 1) ↔ x ∉ P.asIdeal := by
  rw [← val_inv_le_one P hx]
  constructor
  · intro h
    have := h P
    rwa [mul_ap, single_same, one_mul] at this
  · intro h Q
    by_cases hQ : Q = P
    · subst hQ
      rwa [mul_ap, single_same, one_mul]
    · rw [mul_ap, single_ne hQ, zero_mul, map_zero]
      exact zero_le
end GlobalTheory.PlaceIdem
