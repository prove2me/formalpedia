-- Prove2me | solution 1 for Formalism.L2.KerInert.Dict.biaddInert_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:40:25.142967+00:00
-- url     : https://prove2.me/submissions/a0762c6e-2648-4e97-b0d4-5dce62a38c2f

import Definitions.hex_7c.hex_08.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBeW
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_f0.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstGeometricConditionOfProperties
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_90.hex_3f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeWInertOfSigma
import Theorems.hex_ac.hex_83.Thm_Formalism_L2_KerInert_Dict_biadd_of_ph
import Theorems.hex_d8.hex_cf.Thm_Formalism_L2_KerInert_Dict_formal_phase_agree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Dict
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Dict
theorem _root_.solution (hS : SigmaCurveInert) : BiaddInert := by
  intro D p _ cc δ g hA h5 hI hW
  obtain ⟨s2, -, hR⟩ := hS D p cc δ g hA h5 hI hW
  have hOk : g.Ok := hA.2.2.2.2
  exact biadd_of_ph g hOk (by omega) s2 (formal_phase_agree p g s2 hOk hR)
end Formalism.L2.KerInert.Dict
