-- Prove2me | solution 1 for GlobalTheory.DetIdlValue.pow_toNat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:16.937333+00:00
-- url     : https://prove2.me/submissions/98a73f4f-d4dd-4434-b5ed-c150d5072c4a

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_8c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnderEqIffMapLe
import Definitions.hex_83.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdSubEqOrdDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.DetIdlValue
variable {X : Fields} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)}
namespace GlobalTheory.DetIdlValue
theorem _root_.solution {G : Type} [CommGroup G] (a : G) (k : ℤ) : a ^ k.toNat * a⁻¹ ^ (-k).toNat = a ^ k := by
  rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_sub, Int.toNat_sub_toNat_neg]
end GlobalTheory.DetIdlValue
