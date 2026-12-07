-- Prove2me | Theorems.hex_0f.hex_72.Thm_GlobalTheory_CompanionTheory_TateRes_zi_eq
-- name    : GlobalTheory.CompanionTheory.TateRes.zi_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:49.664904+00:00
-- url     : https://prove2.me/theorems/0f729bd8-b266-58e9-bd2c-6ecdf387d1cb
-- title:
--   Tate Res: zi eq
-- statement:
--   The Tate Res construction uses the zi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L215-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L215-L241

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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

theorem GlobalTheory.CompanionTheory.TateRes.zi_eq (w : InfinitePlace F) {f : IdeleGroup F → ℝ≥0∞} (hf : Measurable f) (s : ℝ) :
    zi f s = ∫⁻ y, ENNReal.ofReal (Real.exp ((s - 1) * y)) * (ENNReal.ofReal (Real.exp y) *
      ∫⁻ u in normOneFundamentalDomain F,
        th f ((u : IdeleGroup F) * moduleSection w (expPos y)) ∂normOneMeasure F) := by sorry
