-- Prove2me | solution 2 for Formalism.L2.KerInert.AlgTP.algT_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:58:49.206917+00:00
-- url     : https://prove2.me/submissions/74b0b5b1-a216-474b-b56d-946f019ae082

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
namespace Formalism.L2.KerInert.AlgTP
theorem _root_.solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) {χ : Formalism.MainNotions.TaylorLogMetric.IdE D → ℂ}
    (hcc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc) (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hχ : Formalism.MainNotions.TaylorLogMetric.IsChi D χ) : B.AlgT χ :=
  algebraic_translates_all_data D cc δ B χ hcc hδ hχ
end Formalism.L2.KerInert.AlgTP
