-- Prove2me | Theorems.hex_07.hex_d3.Thm_GlobalTheory_MomOne_FrameChange_beta_sum_left
-- name    : GlobalTheory.MomOne.FrameChange.beta_sum_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:46.441641+00:00
-- url     : https://prove2.me/theorems/07d3e675-2fb0-4542-a89f-9c71b60b7a98
-- title:
--   Frame Change: beta sum left
-- statement:
--   The Frame Change construction uses the beta sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPadicIntFrameChangeEtaleBasis.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPadicIntFrameChangeEtaleBasis.lean#L14-L22

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_df.hex_78.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPadicIntFrameChangeEtaleBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FrameChange
variable {g : ℕ}

theorem GlobalTheory.MomOne.FrameChange.beta_sum_left {κ : Type} [Fintype κ] (d : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (c : κ → ℂ)
    (v : κ → Fin g → ℂ) (w : Fin g → ℂ) :
    beta d Hm (∑ k, c k • v k) w = ∑ k, c k * beta d Hm (v k) w := by sorry
