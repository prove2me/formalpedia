-- Prove2me | Theorems.hex_13.hex_93.Thm_GlobalTheory_MinorDecay_minor_bound
-- name    : GlobalTheory.MinorDecay.minor_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:51:25.128744+00:00
-- url     : https://prove2.me/theorems/139320a7-efe8-59f9-b9c9-acf2a8d92d67
-- title:
--   Minor Decay: minor bound
-- statement:
--   The Minor Decay construction uses the minor bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdLeadMinorDecay.lean#L94-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdLeadMinorDecay.lean#L94-L135

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_e2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CumulantLowerBoundOfBoundedCentredStatement
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadMinorExpHermitianEqConvexExpSumStatement
import Definitions.hex_07.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivLeadMinorExpHermitianZeroDiagStatement
import Definitions.hex_66.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSumEigenvaluesNoncompactPartLeStatement
import Definitions.hex_90.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsLeWeightedSumBlockVariancesOfGapStatement
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.MinorDecay

theorem GlobalTheory.MinorDecay.minor_bound {n : ℕ} {ε : Fin n → Bool} {Y : Matrix (Fin n) (Fin n) ℂ} (h : inP ε Y)
    (R : ℝ) (hR : R = Real.sqrt (2 * ((min (univ.filter fun a => ε a = true).card
      (univ.filter fun a => ε a = false).card : ℕ) : ℝ)) * Real.sqrt (hs Y))
    (l : ℕ) (hl : l ≤ n) :
    0 < (leadMinor (NormedSpace.exp Y) l hl).re ∧ (leadMinor (NormedSpace.exp Y) l hl).im = 0 ∧
      min 1 (1 / R) * (∑ a : Fin n, ∑ b : Fin n,
        if l ≤ a.val ∧ b.val < l then ‖Y a b‖ ^ 2 else 0) / 4
        ≤ Real.log (leadMinor (NormedSpace.exp Y) l hl).re := by sorry
