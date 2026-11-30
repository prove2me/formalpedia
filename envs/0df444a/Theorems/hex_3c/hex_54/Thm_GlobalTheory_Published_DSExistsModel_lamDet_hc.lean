-- Prove2me | Theorems.hex_3c.hex_54.Thm_GlobalTheory_Published_DSExistsModel_lamDet_hc
-- name    : GlobalTheory.Published.DSExistsModel.lamDet_hc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:49:25.606838+00:00
-- url     : https://prove2.me/theorems/3c5485a9-a1df-53e3-9b5a-cf751e77c07c
-- title:
--   DSExists Model: lam Det hc
-- statement:
--   The DSExists Model construction uses the lam Det hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/LowestRankThree.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/LowestRankThree.lean#L34-L38

import Mathlib
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_24.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LowestRankThree_f0832d4281715cd2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DSExistsModel

theorem GlobalTheory.Published.DSExistsModel.lamDet_hc (n : ℕ) (m : ℤ) : Formalism.QuantumDeterminants.IsHCParam (lamDet n m) := by sorry
