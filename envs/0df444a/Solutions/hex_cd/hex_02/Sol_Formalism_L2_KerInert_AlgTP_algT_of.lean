-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgTP.algT_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:53:00.37718+00:00
-- url     : https://prove2.me/submissions/531b3659-0013-464e-9a35-43576f7e8f79

import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Definitions.hex_d3.hex_27.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgebraicTranslatesAllData
import Theorems.hex_c9.hex_57.Thm_Formalism_L2_KerInert_AlgTP_algebraic_translates_all_data
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.AlgTP
open NumberField Formalism.BasicNotions Formalism.L2.Ker
theorem solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) {χ : Formalism.MainNotions.TaylorLogMetric.IdE D → ℂ}
    (hcc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc) (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hχ : Formalism.MainNotions.TaylorLogMetric.IsChi D χ) : B.AlgT χ := by
  exact algebraic_translates_all_data D cc δ B χ hcc hδ hχ
