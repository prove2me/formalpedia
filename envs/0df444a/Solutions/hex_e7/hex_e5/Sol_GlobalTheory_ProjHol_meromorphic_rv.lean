-- Prove2me | solution 1 for GlobalTheory.ProjHol.meromorphic_rv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:09:17.798122+00:00
-- url     : https://prove2.me/submissions/091fb8fa-45c1-4ca8-b3aa-6dac370b8ce2

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
import Theorems.hex_43.hex_7b.Thm_GlobalTheory_ProjHol_rv_mul
import Theorems.hex_58.hex_37.Thm_GlobalTheory_ProjHol_inChart_iff
import Theorems.hex_81.hex_67.Thm_GlobalTheory_ProjHol_exists_inChart
import Theorems.hex_29.hex_d4.Thm_GlobalTheory_ProjHol_eventually_inChart
import Theorems.hex_37.hex_44.Thm_GlobalTheory_ProjHol_analyticAt_rv
import Theorems.hex_37.hex_1d.Thm_GlobalTheory_ProjHol_eventually_nhdsNE_inChart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjHol
variable {N : ℕ}
variable {φ ψ : ℂ → (Sp ℂ ⟶ PSpace ℂ N)}
namespace GlobalTheory.ProjHol
theorem _root_.solution (hφ : IsHolTo (Set.univ : Set ℂ) φ) {z₀ : ℂ} {k : Fin (N + 1)}
    (h₀ : InChart (φ z₀) k) (j : Fin (N + 1)) : Meromorphic fun w => rv (φ w) k j := fun z => by
  obtain ⟨i, hi⟩ := exists_inChart (φ z)
  refine ((analyticAt_rv hφ hi j).meromorphicAt.div (analyticAt_rv hφ hi k).meromorphicAt).congr ?_
  filter_upwards [eventually_nhdsNE_inChart hφ h₀ z, nhdsWithin_le_nhds (eventually_inChart hφ hi)] with w a b
  rw [Pi.div_apply, div_eq_iff ((inChart_iff b k).1 a), mul_comm, rv_mul b a]
end GlobalTheory.ProjHol
