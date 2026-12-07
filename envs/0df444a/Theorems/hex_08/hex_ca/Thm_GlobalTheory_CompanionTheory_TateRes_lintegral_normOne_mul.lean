-- Prove2me | Theorems.hex_08.hex_ca.Thm_GlobalTheory_CompanionTheory_TateRes_lintegral_normOne_mul
-- name    : GlobalTheory.CompanionTheory.TateRes.lintegral_normOne_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:30.67025+00:00
-- url     : https://prove2.me/theorems/08ca2d9a-7f62-5988-9e2e-130bbc63f175
-- title:
--   Tate Res: lintegral norm One mul
-- statement:
--   The Tate Res construction uses the lintegral norm One mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L194-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L194-L213

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.TateRes.lintegral_normOne_mul (a : IdeleGroup F) {f : IdeleGroup F → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f ((u : IdeleGroup F) * a) ∂normOneMeasure F =
      ∫⁻ u in normOneFundamentalDomain F, th f ((u : IdeleGroup F) * a) ∂normOneMeasure F := by sorry
