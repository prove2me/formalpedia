-- Prove2me | solution 1 for Formalism.L2.KerInert.ThetaInverseLemmas.tauE_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:20:54.790635+00:00
-- url     : https://prove2.me/submissions/9b94de34-27cb-413a-a3f8-eb830ea58d48

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_ea.hex_c8.Thm_Formalism_MainNotions_Ext_test_vector_mem_schwartz_bruhat
import Theorems.hex_99.hex_ca.Thm_P2M_Formalism_MainNotions_GL3Theta_lamC_mem__e980fd872bda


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.ThetaInverseLemmas
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA IntegralOrthonormalChange
open scoped Matrix
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.KerInert.ThetaInverseLemmas
theorem _root_.solution (x : D.host.E) : tauE D lam x = lamC lam (D.host.φ₀ x) := by
  rw [lamC_mem' lam (test_vector_mem_schwartz_bruhat D x)]
  rfl
end Formalism.L2.KerInert.ThetaInverseLemmas
