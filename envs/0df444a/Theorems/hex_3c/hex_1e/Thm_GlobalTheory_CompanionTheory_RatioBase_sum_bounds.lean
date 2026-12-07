-- Prove2me | Theorems.hex_3c.hex_1e.Thm_GlobalTheory_CompanionTheory_RatioBase_sum_bounds
-- name    : GlobalTheory.CompanionTheory.RatioBase.sum_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:25.380034+00:00
-- url     : https://prove2.me/theorems/3c1e3f70-29ac-56b7-8626-b85db7c4ab06
-- title:
--   Ratio Base: sum bounds
-- statement:
--   The Ratio Base construction uses the sum bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L113-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L113-L128

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF

theorem GlobalTheory.CompanionTheory.RatioBase.sum_bounds {e : ℝ} (he : e = 0 ∨ e = 1 ∨ e = -1) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (n + 1), e ^ i ∧ ∑ i ∈ Finset.range (n + 1), e ^ i ≤ ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i := by sorry
