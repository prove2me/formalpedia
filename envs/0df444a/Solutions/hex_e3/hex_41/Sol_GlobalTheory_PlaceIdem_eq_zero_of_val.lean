-- Prove2me | solution 1 for GlobalTheory.PlaceIdem.eq_zero_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:28:14.193157+00:00
-- url     : https://prove2.me/submissions/9ad5b92d-7cac-403a-ab41-5b595cc3f430

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles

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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (y : P.adicCompletion E)
    (h : ∀ n : ℕ, Valued.v y ≤ WithZero.exp (-(n : ℤ))) : y = 0 := by
  by_contra hy
  have h0 : Valued.v y ≠ 0 := by rwa [Ne, map_eq_zero]
  have h1 := h ((WithZero.log (Valued.v y)).natAbs + 1)
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp, WithZero.log_exp] at h1
  omega
end GlobalTheory.PlaceIdem
