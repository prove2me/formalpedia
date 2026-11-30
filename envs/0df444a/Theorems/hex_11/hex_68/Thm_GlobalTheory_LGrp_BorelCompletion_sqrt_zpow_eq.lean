-- Prove2me | Theorems.hex_11.hex_68.Thm_GlobalTheory_LGrp_BorelCompletion_sqrt_zpow_eq
-- name    : GlobalTheory.LGrp.BorelCompletion.sqrt_zpow_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:22:16.333917+00:00
-- url     : https://prove2.me/theorems/11682203-b136-5296-be2c-6e3ae61c4c37
-- title:
--   Borel Completion: sqrt zpow eq
-- statement:
--   The Borel Completion construction uses the sqrt zpow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeltaHalfMulUnrTorus.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeltaHalfMulUnrTorus.lean#L89-L95

import Mathlib
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_13.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUniMat
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeltaHalfMulUnrTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.LGrp ValuativeRel NumberField IsDedekindDomain
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.LGrp GlobalTheory.LGrp.BorelCompletion
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.LGrp.BorelCompletion.sqrt_zpow_eq (q : ℕ) (m e : ℤ) :
    ((Real.sqrt (((q : ℝ) ^ m) ^ e) : ℝ) : ℂ) = (q : ℂ) ^ ((m : ℂ) * ((e : ℂ) / 2)) := by sorry
