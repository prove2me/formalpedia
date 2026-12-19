-- Prove2me | solution 1 for GlobalTheory.RgGu.Nup2.nuPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:53:12.54958+00:00
-- url     : https://prove2.me/submissions/66491bbe-15f8-405b-a0b6-88ecaf3e5671

import Mathlib
import Definitions.hex_67.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_NuPairInjectivity_DerivSub
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_28.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NuPairOfDerivativesJacquetStatement
import Definitions.hex_5d.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JmThetaHoldsStatement
import Definitions.hex_aa.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHoldsStatement
import Definitions.hex_8c.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_NuPairInjectivity_NuPair
import Theorems.hex_ff.hex_89.Thm_GlobalTheory_RgGu_Nup2_derivSub_main
import Theorems.hex_f4.hex_f2.Thm_GlobalTheory_T_derivative_jacquet_holds
import Theorems.hex_ea.hex_40.Thm_GlobalTheory_T_jm_theta_holds
import Theorems.hex_58.hex_7e.Thm_GlobalTheory_T_nu_pair_of_derivatives_jacquet
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RgGu GlobalTheory.RgGu.Nup2
namespace GlobalTheory.RgGu.Nup2
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.BZSeg.NuPair k := fun k _ _ _ _ =>
  GlobalTheory.T.nu_pair_of_derivatives_jacquet k PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
    (GlobalTheory.T.derivative_jacquet_holds k PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top)
    (GlobalTheory.T.jm_theta_holds k PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top)
    (derivSub_main k PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top)
end GlobalTheory.RgGu.Nup2
