-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.modularJ_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T04:52:27.992676+00:00
-- url     : https://prove2.me/submissions/1298d5e7-f1aa-4dfc-93a7-77bc7b1879d1

import Mathlib
import Definitions.hex_4f.hex_42.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariant
import Definitions.hex_c3.hex_ef.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationEisenstein
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Theorems.hex_88.hex_96.Thm_GroundTheory_Global_Elliptic_weierstrassCurve_j_eq_iff
import Theorems.hex_7b.hex_fd.Thm_GroundTheory_Global_Elliptic_weierstrassCurve_latticeOfTau_j


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology Set
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (τ τ' : UpperHalfPlane) :
    modularJ τ = modularJ τ' ↔ ∃ c : ℂ, c ≠ 0 ∧
      ((latticeOfTau τ').lattice : Set ℂ) = (c * ·) '' (latticeOfTau τ).lattice := by
  rw [← weierstrassCurve_latticeOfTau_j, ← weierstrassCurve_latticeOfTau_j, weierstrassCurve_j_eq_iff]
end GroundTheory.Global.Elliptic
