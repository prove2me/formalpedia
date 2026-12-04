-- Prove2me | Theorems.hex_1d.hex_46.Thm_PositivityTheory_Rg_Rs_l2glue_count_le
-- name    : PositivityTheory.Rg.Rs.l2glue.count_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:45:34.875482+00:00
-- url     : https://prove2.me/theorems/1d46e9b6-95ac-5346-ad3b-250497d52d82
-- title:
--   l2glue: count le
-- statement:
--   The l2glue construction uses the count le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/L2Gluing/IntegralLeToReal.lean#L91-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/L2Gluing/IntegralLeToReal.lean#L91-L116

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_82.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralEnormSqLe
import Definitions.hex_fc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoSetLIntegralDiffCompactCovering
import Definitions.hex_9c.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNormSqLeToRealLintegralEnormSq
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_94.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountableSubgroupClosure
import Definitions.hex_d2.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2Gluing_IntegralLeToReal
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
open scoped ENNReal
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.l2glue
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.l2glue.count_le (hC : An.Count) {r : ℕ} (hr : 0 < r) (hrn : r < n) {D : Set (UPos n r → AdeleRing (𝓞 K) K)}
    {Q : Set (AdelicGLn.AdelicGL K n)} (hD : IsCompact D) (hQ : IsCompact Q) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, {γ : An.lat K n | (γ : AdelicGLn.AdelicGL K n) * x ∈ sset K n r t D Q}.encard ≤
      (⌈C * Real.exp (2 * An.rho K n r * t)⌉₊ : ℕ) := by sorry
