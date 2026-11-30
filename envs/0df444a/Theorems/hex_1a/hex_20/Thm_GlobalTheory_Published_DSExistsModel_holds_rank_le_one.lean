-- Prove2me | Theorems.hex_1a.hex_20.Thm_GlobalTheory_Published_DSExistsModel_holds_rank_le_one
-- name    : GlobalTheory.Published.DSExistsModel.holds_rank_le_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:24:58.342855+00:00
-- url     : https://prove2.me/theorems/1a201c12-15eb-5754-acbc-1d9d3aa7b095
-- title:
--   DSExists Model: holds rank le one
-- statement:
--   The DSExists Model construction uses the holds rank le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/LowestRankThree.lean#L104-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/LowestRankThree.lean#L104-L120

import Mathlib
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_24.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LowestRankThree_f0832d4281715cd2
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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

theorem GlobalTheory.Published.DSExistsModel.holds_rank_le_one (N : ℕ) (hN : N ≤ 1) (ε : Fin N → Bool) (lam : Fin N → ℝ)
    (h : Formalism.QuantumDeterminants.IsHCParam lam) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (σ : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)), IsDS ε lam σ := by sorry
