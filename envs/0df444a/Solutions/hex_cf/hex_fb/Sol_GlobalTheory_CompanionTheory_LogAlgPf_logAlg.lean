-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogAlgPf.logAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:58:47.40218+00:00
-- url     : https://prove2.me/submissions/a2859095-76f9-4270-bbe9-71db40537de4

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
import Theorems.hex_09.hex_73.Thm_GlobalTheory_CompanionTheory_LogAlgPf_DP_comb
import Theorems.hex_7a.hex_47.Thm_GlobalTheory_CompanionTheory_LogAlgPf_FF_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogAlgPf
open Polynomial
namespace GlobalTheory.CompanionTheory.LogAlgPf
theorem _root_.solution : CrystallineSemistableComparison.E.LogAlg := by
  intro S _ _ T γ hγ x y hx hy
  have hγ' : γ = dv := by
    funext k u
    exact hγ k u
  subst hγ'
  refine ⟨DP.comb hx hy, fun N => ?_⟩
  obtain ⟨c, hc, e⟩ := FF_mem (T := T) hx hy N
  refine ⟨c, hc, ?_⟩
  change large₂ N (x + y + x * y) = large₂ N x + large₂ N y + _
  unfold FF at e
  linear_combination e
end GlobalTheory.CompanionTheory.LogAlgPf
