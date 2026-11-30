-- Prove2me | solution 1 for GlobalTheory.FourthRootStd.lam_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:08:50.168516+00:00
-- url     : https://prove2.me/submissions/d30e631d-b8ee-4238-8d23-3eb47cfd9c7e

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_05.hex_c9.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkChi
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Theorems.hex_b3.hex_11.Thm_GlobalTheory_FourthRootStd_lam_mul
import Theorems.hex_9a.hex_f1.Thm_GlobalTheory_FourthRootStd_theta_eq
import Theorems.hex_42.hex_e0.Thm_Formalism_ELL_WeierstrassChordSeries_lam_mul
import Theorems.hex_a4.hex_d2.Thm_Formalism_L2_Th1_A_Fgl1_lam_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open GlobalTheory GlobalTheory.FourthRootStd
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace GlobalTheory.FourthRootStd
theorem _root_.solution {w : ℂ} (hw : w ∈ TaylorLogMetric.lamOf D cc δ) : cmTheta 1 D.host.d * w ∈ TaylorLogMetric.lamOf D cc δ := by
  rw [theta_eq]; exact lam_mul _ hw
end GlobalTheory.FourthRootStd
