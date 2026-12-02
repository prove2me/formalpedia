-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_jL_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:52.506356+00:00
-- url     : https://prove2.me/submissions/968f12c0-8309-4a0d-9f66-bcd38966381c

import Definitions.hex_36.hex_7c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_Bridge
import Definitions.hex_83.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Homothety
import Definitions.hex_41.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_BrExistsSqInv
import Theorems.hex_d5.hex_88.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_g2_smul_lattice
import Theorems.hex_7a.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_jL_eq
import Theorems.hex_da.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_discr_smul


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
theorem _root_.solution (Λ : AddSubgroup ℂ) (c : ℂ) (hc : c ≠ 0) : jL (c • Λ) = jL Λ := by
  rw [br_jL_eq, br_jL_eq, g2_smul_lattice Λ c hc, discr_smul Λ c hc]
  have h12 : (c ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hc)
  have : 1728 * ((c ^ 4)⁻¹ * g2 Λ) ^ 3 = (c ^ 12)⁻¹ * (1728 * g2 Λ ^ 3) := by
    rw [mul_pow, inv_pow, ← pow_mul]; ring
  rw [this, mul_div_mul_left _ _ h12]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
