-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.g3_smul_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:40:10.386152+00:00
-- url     : https://prove2.me/submissions/f828edeb-2be7-4ade-8402-ccb9e949ceab

import Definitions.hex_36.hex_7c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_Bridge
import Definitions.hex_83.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Homothety
import Definitions.hex_41.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_BrExistsSqInv
import Theorems.hex_c0.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_eisG_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive LinkPer KroneckerLimit DedekindFactor)
open Formalism.MainNotions.TaylorLogMetric (lamConj lamOf embT meanLogOm DataIn tor0 IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice per22 logOmVal)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
theorem _root_.solution (Λ : AddSubgroup ℂ) (c : ℂ) (hc : c ≠ 0) : g3 (c • Λ) = (c ^ 6)⁻¹ * g3 Λ := by
  unfold g3; rw [eisG_smul Λ c hc]; ring
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
