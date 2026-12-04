-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__psh_mono_db0aa71961a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:14:28.786813+00:00
-- url     : https://prove2.me/submissions/6b5315d6-f8eb-4fb6-ab4a-a5a1a9d192e5

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF
import Definitions.hex_c6.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvCEqZeroIffOfSameOrbit
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_6f.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsoLineOnEquivalenceStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_99.hex_11.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TendstoEpsT
import Theorems.hex_16.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_isPsh_of_isPosPot
import Theorems.hex_3d.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Regular_isPsh_congr_05465f95f447
import Theorems.hex_49.hex_97.Thm_P2M_LevelTowerAlt_Comparison__pot_rsmul_c382fb82da77
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_9f.hex_79.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_congr
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.Build
open MvPolynomial (rename)
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {P Θ : LocPot X} (hP : IsPotential A P)
    (hΘ : IsPotential A Θ) (hΘp : IsPosPot A Θ) {c c' : ℝ} (hc : c ≤ c') (h : IsPsh A (P + Θ.rsmul c)) :
    IsPsh A (P + Θ.rsmul c') := by
  have h7 := isPshAdd A _ _ (isPotentialAdd _ _ _ hP (pot_rsmul hΘ c)) (pot_rsmul hΘ (c' - c)) h
    (isPshRsmul A _ _ (sub_nonneg.2 hc) hΘ (TailBoundAlt.isPsh_of_isPosPot _ _ hΘp))
  refine TailBoundAlt.isPsh_congr A _ _ h7 (fun x y hy => ⟨hy, hy.2⟩) ?_
  funext x y
  show _ + _ * Θ.φ x y = P.φ x y + c * Θ.φ x y + _ * Θ.φ x y
  show P.φ x y + _ = _
  ring
end LevelTowerAlt.Comparison₂
