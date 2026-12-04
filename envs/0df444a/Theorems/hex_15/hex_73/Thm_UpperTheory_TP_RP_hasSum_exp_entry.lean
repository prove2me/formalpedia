-- Prove2me | Theorems.hex_15.hex_73.Thm_UpperTheory_TP_RP_hasSum_exp_entry
-- name    : UpperTheory.TP.RP.hasSum_exp_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:09.31206+00:00
-- url     : https://prove2.me/theorems/15734e90-4366-585a-8c86-9758cfaeccb7
-- title:
--   RP: has Sum exp entry
-- statement:
--   The RP construction uses the has Sum exp entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L265-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L265-L268

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b4.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_LinDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.RealLift
open UpperTheory UpperTheory.TP UpperTheory.TP.RP
variable {σ : Type} [Fintype σ] [DecidableEq σ]
open scoped Matrix.Norms.Operator

theorem UpperTheory.TP.RP.hasSum_exp_entry (Y : Matrix σ σ ℂ) (a b : σ) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * (Y ^ n) a b) (NormedSpace.exp Y a b) := by sorry
