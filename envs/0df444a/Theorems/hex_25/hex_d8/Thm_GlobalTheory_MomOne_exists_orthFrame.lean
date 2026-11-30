-- Prove2me | Theorems.hex_25.hex_d8.Thm_GlobalTheory_MomOne_exists_orthFrame
-- name    : GlobalTheory.MomOne.exists_orthFrame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:02:27.415731+00:00
-- url     : https://prove2.me/theorems/25d80bee-9a11-55d6-80f0-5c28d0f56b6f
-- title:
--   Mom One: exists orth Frame
-- statement:
--   The Mom One construction uses the exists orth Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsOrthogonalFrameNormsCoprimeOfUnimodular.lean#L388-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsOrthogonalFrameNormsCoprimeOfUnimodular.lean#L388-L419

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsOrthogonalFrameNormsCoprimeOfUnimodular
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
open scoped ComplexConjugate BigOperators ComplexOrder
variable {g : ℕ}

theorem GlobalTheory.MomOne.exists_orthFrame : ∀ (q g : ℕ) (S : _root_.Formalism.L2.Ker.JMB.Setup g),
    q.Prime → S.Ok → ¬ q ∣ S.d → ∃ (x : Fin g → Fin g → ℂ) (a : Fin g → ℕ), (∀ i, x i ∈ S.La) ∧
      (∀ i j, _root_.Formalism.L2.Ker.JMB.beta S.d S.Hm (x i) (x j) = if i = j then (a i : ℂ) else 0) ∧
      ∀ i, 0 < a i ∧ Nat.Coprime (a i) q := by sorry
