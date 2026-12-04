-- Prove2me | solution 1 for Formalism.L2.KerInert.IwahoriBlocks.endIntInert_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:19:24.749788+00:00
-- url     : https://prove2.me/submissions/5b87fd47-6692-448c-b801-56dc8997117b

import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
import Definitions.hex_de.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_VarChange
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Definitions.hex_87.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PadicNormTwoHundredSixteenEqOneOfFiveLe
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_97.hex_80.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_EndIntegral
import Definitions.hex_26.hex_c8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ShortWIntModel
import Definitions.hex_f2.hex_f4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_LatITopBasis
import Definitions.hex_0c.hex_ce.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_LeadingConstantNeZero
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Theorems.hex_7d.hex_96.Thm_Formalism_L2_KerInert_IwahoriBlocks_coeffIn_g
import Theorems.hex_fa.hex_88.Thm_Formalism_L2_KerInert_IwahoriBlocks_integralMv_of_endInt
import Theorems.hex_ff.hex_aa.Thm_Formalism_L2_KerInert_IwahoriBlocks_endInt_omega
import Theorems.hex_0c.hex_49.Thm_Formalism_L2_KerInert_IwahoriBlocks_endInt_OK
import Theorems.hex_78.hex_d3.Thm_Formalism_L2_Th1_C_curveFrame
import Theorems.hex_7f.hex_f5.Thm_Formalism_L2_Th1_C_endIntClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.IwahoriBlocks
open NumberField Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
namespace Formalism.L2.KerInert.IwahoriBlocks
theorem _root_.solution (hInv : Formalism.L2.KerInert.Sigma.InvAlg) : EndIntInert := by
  intro D p _ cc δ g hAt h5 hIn hOW α hα
  have hOk : g.Ok := hAt.2.2.2.2
  obtain ⟨ι, hι, hEg⟩ := endInt_omega hInv D p cc δ g hAt h5 hIn hOW
  obtain ⟨hLP, -, -, -, -⟩ := Formalism.L2.Th1.C.curveFrame ℂ_[p] (RB p) g.W (coeffIn_g g hOk)
  have hRB : IsClosed ((RB p : Subring ℂ_[p]) : Set ℂ_[p]) :=
    isClosed_le continuous_norm continuous_const
  have hcl := Formalism.L2.Th1.C.endIntClosed ℂ_[p] (RB p) hRB (Formalism.L2.Th1.A.logSer g.W) (Formalism.L2.Th1.A.expSer g.W) hLP.1
  have hmaps : Set.MapsTo Prod.fst (Set.range fun a : 𝓞 D.host.K =>
      (tauK D g.lam (a : D.host.K), tauKc D g.lam (a : D.host.K)))
      {c : ℂ_[p] | Formalism.L2.Th1.C.EndInt (RB p) (Formalism.L2.Th1.A.logSer g.W) (Formalism.L2.Th1.A.expSer g.W) c} := by
    rintro _ ⟨a, rfl⟩
    exact endInt_OK D p g hOk ι hι hEg a
  exact integralMv_of_endInt g hOk α.1 (hcl.closure_subset (map_mem_closure continuous_fst hα hmaps))
end Formalism.L2.KerInert.IwahoriBlocks
