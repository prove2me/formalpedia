-- Prove2me | Theorems.hex_1b.hex_a8.Thm_GlobalTheory_CompanionTheory_RgFdNorm_mass_of_normAt
-- name    : GlobalTheory.CompanionTheory.RgFdNorm.mass_of_normAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T17:12:06.076447+00:00
-- url     : https://prove2.me/theorems/1ba8bc60-3ac9-5234-abc9-0a297e5beb5a
-- title:
--   Rg Fd Norm: mass of norm At
-- statement:
--   The Rg Fd Norm construction uses the mass of norm At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormInductionOfEstimates.lean#L135-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormInductionOfEstimates.lean#L135-L146

import Mathlib
import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_9d.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdConsA
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFdNorm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgFd
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgFdNorm.mass_of_normAt (hS : HsInt) {ε : Fin n → Bool} {lam : Fin n → ℝ} (hN : NormAt ε lam)
    (T : KType ε (lowK ε lam)) (μ : Fin n → ℤ) (hμ : IsMu lam μ) :
    ∫⁻ z, ENNReal.ofReal (hI T μ (pP (toM z.1)) z.2) ∂(PP ε) = ENNReal.ofReal (1 / dimVlam lam) := by sorry
