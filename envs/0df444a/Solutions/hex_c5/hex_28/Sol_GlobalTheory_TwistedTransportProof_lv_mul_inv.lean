-- Prove2me | solution 1 for GlobalTheory.TwistedTransportProof.lv_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:21:29.819483+00:00
-- url     : https://prove2.me/submissions/cd95a1e4-291b-4905-b234-761a059b938e

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_a8.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransportPrinc
import Definitions.hex_cb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatioConjOfToricRatioConjugates
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomothetyLatSum
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassInvOfUnitTrivial
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValCoordOfMemHatOUnits
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_49.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTransportOfLatClaims
import Theorems.hex_e3.hex_dd.Thm_GlobalTheory_TwistedTransportProof_lv_mul
import Theorems.hex_da.hex_65.Thm_GlobalTheory_TwistedTransportProof_lv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
open GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols (IsTwistedSum IsSymbol conjChar classOf)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt IsConjChar upIdele IsLatOf)
open GlobalTheory.ToricTransport (coordIn IsDatum TwistedTransport)
open GlobalTheory GlobalTheory.TwistedTransportProof
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.TwistedTransportProof
theorem _root_.solution (χ : HChar E) (s : ℕ) (y z : (Af E)ˣ) : lv χ s (y * z⁻¹) = lv χ s y * (lv χ s z)⁻¹ := by
  have h := lv_mul χ s (y * z⁻¹) z
  rw [inv_mul_cancel_right] at h
  rw [h, mul_inv_cancel_right₀ (lv_ne_zero χ s z)]
end GlobalTheory.TwistedTransportProof
