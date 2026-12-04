-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_idx__0b9db494c42a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:46:36.81389+00:00
-- url     : https://prove2.me/submissions/11840d86-4cdc-4302-9d44-865cb52a13ab

import Mathlib
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Theorems.hex_26.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_fg_of_nsmul_le
import Theorems.hex_c6.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_up
import Theorems.hex_0f.hex_25.Thm_Formalism_L2_Th1_H_Inh_relIdx_ne_zero_of_fg
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up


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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmTheta)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable (B : Base D cc δ)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO
theorem _root_.solution : relIdx (stdLat B.L (Fin 4 × D.what₂.Tau))
    (imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM)) ≠ 0 := by
  obtain ⟨N, hN, h⟩ := up B
  have := fg_of_nsmul_le _ (stdLat B.L (Fin 4 × D.what₂.Tau)) N hN h
  exact Formalism.L2.Th1.H.Inh.relIdx_ne_zero_of_fg _ _ N hN h
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO
