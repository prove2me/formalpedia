-- Prove2me | Theorems.hex_26.hex_4c.Thm_GlobalTheory_CompanionTheory_TateRes_fiber_translate
-- name    : GlobalTheory.CompanionTheory.TateRes.fiber_translate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:09:41.123867+00:00
-- url     : https://prove2.me/theorems/264c4a7f-64a8-531b-8e14-cb8a69d6cfe5
-- title:
--   Tate Res: fiber translate
-- statement:
--   The Tate Res construction uses the fiber translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L336-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L336-L345

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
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

theorem GlobalTheory.CompanionTheory.TateRes.fiber_translate {f : IdeleGroup F → ℝ≥0∞} (a b : IdeleGroup F) (hab : md a = md b) :
    ∫⁻ u in normOneFundamentalDomain F, Phi f ((u : IdeleGroup F) * a) ∂normOneMeasure F =
      ∫⁻ u in normOneFundamentalDomain F, Phi f ((u : IdeleGroup F) * b) ∂normOneMeasure F := by sorry
