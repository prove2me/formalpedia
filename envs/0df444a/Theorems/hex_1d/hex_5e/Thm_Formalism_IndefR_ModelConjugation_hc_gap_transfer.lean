-- Prove2me | Theorems.hex_1d.hex_5e.Thm_Formalism_IndefR_ModelConjugation_hc_gap_transfer
-- name    : Formalism.IndefR.ModelConjugation.hc_gap_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:39.203788+00:00
-- url     : https://prove2.me/theorems/1d5ef433-4226-571a-bb91-f25897c6e343
-- title:
--   Model Conjugation: hc gap transfer
-- statement:
--   The Model Conjugation construction uses the hc gap transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean#L105-L113

import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.ModelConjugation.hc_gap_transfer {n n' : ℕ} (hN : n = n') (lamM : Fin n → ℝ) (εM : Fin n → Bool) (lamX : Fin n' → ℝ)
    (εX : Fin n' → Bool) (hε : ∀ a, εM a = εX (Fin.rev (finCongr hN a)))
    (hl : ∀ a, lamM a = -lamX (Fin.rev (finCongr hN a))) (h : ℝ) (hc : Formalism.QuantumDeterminants.IsHCParam lamM)
    (hg : Formalism.QuantumDeterminants.GapAtLeast εM lamM h) : Formalism.QuantumDeterminants.IsHCParam lamX ∧ Formalism.QuantumDeterminants.GapAtLeast εX lamX h := by sorry
