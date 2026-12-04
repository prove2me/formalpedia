-- Prove2me | Theorems.hex_35.hex_93.Thm_GlobalTheory_MinorDecay_prod_leadMinor_decay
-- name    : GlobalTheory.MinorDecay.prod_leadMinor_decay
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:58:34.628795+00:00
-- url     : https://prove2.me/theorems/35933e1d-b1b9-5df2-b08f-adf024fd495b
-- title:
--   Minor Decay: prod lead Minor decay
-- statement:
--   The Minor Decay construction uses the prod lead Minor decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdLeadMinorDecay.lean#L150-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProdLeadMinorDecay.lean#L150-L177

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

theorem GlobalTheory.MinorDecay.prod_leadMinor_decay : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (h : ℝ) (X km : Matrix (Fin n) (Fin n) ℂ), IsHCParam lam → GapAtLeast ε lam h → inP ε X → km ∈ Kset ε → (∀ (l : ℕ) (hl : l ≤ n), 0 < (leadMinor (km⁻¹ * NormedSpace.exp X * km) l hl).re ∧ (leadMinor (km⁻¹ * NormedSpace.exp X * km) l hl).im = 0) ∧ ∏ i : Fin (n - 1), (leadMinor (km⁻¹ * NormedSpace.exp X * km) (i.val + 1) (by omega)).re ^ (-(lam ⟨i.val, by omega⟩ - lam ⟨i.val + 1, by omega⟩ + 1)) ≤ Real.exp (-(h / 8) * min (hs X) (Real.sqrt (hs X) / Real.sqrt (2 * ((min (univ.filter fun a => ε a = true).card (univ.filter fun a => ε a = false).card : ℕ) : ℝ)))) := by sorry
