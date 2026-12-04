-- Prove2me | Theorems.hex_1d.hex_f8.Thm_PositivityTheory_Rg_Rs_diffstep_sum_update_sub
-- name    : PositivityTheory.Rg.Rs.diffstep.sum_update_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:40:14.538451+00:00
-- url     : https://prove2.me/theorems/1df87ed4-4a44-51f5-9f1b-b3224472038d
-- title:
--   diffstep: sum update sub
-- statement:
--   The diffstep construction uses the sum update sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConjugationDifferences/ExpDivExpEq.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConjugationDifferences/ExpDivExpEq.lean#L17-L28

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_b1.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNatCastConjMem
import Definitions.hex_59.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNormConjArchLe
import Definitions.hex_8c.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExpDivExpEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open scoped NumberField.AdeleRing Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.diffstep

theorem PositivityTheory.Rg.Rs.diffstep.sum_update_sub {n r : ℕ} (hrn : r < n) (m s : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, Function.update m r (m r - 1) i * s i =
      ∑ i ∈ Finset.range n, m i * s i - s r := by sorry
