-- Prove2me | Theorems.hex_29.hex_a1.Thm_GlobalTheory_MomOne_ThetaLine_im_hf_int
-- name    : GlobalTheory.MomOne.ThetaLine.im_hf_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:01:22.891863+00:00
-- url     : https://prove2.me/theorems/29a1b4e7-2786-41f5-9a34-1c37dc0209b2
-- title:
--   Theta Line: im hf int
-- statement:
--   The Theta Line construction uses the im hf int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaVectorsSetupExistsEqSmul.lean#L22-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ThetaVectorsSetupExistsEqSmul.lean#L22-L35

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsImEqLattice
import Definitions.hex_94.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaVectorsSetupExistsEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
open Matrix
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThetaLine
variable {g : ℕ}

theorem GlobalTheory.MomOne.ThetaLine.im_hf_int {d : ℕ} (hd : 0 < d) (Hm : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℂ)
    (h : beta d Hm x y ∈ OK d) : ∃ k : ℤ, (hf Hm x y).im = k := by sorry
