-- Prove2me | Theorems.hex_2c.hex_0e.Thm_P2M_Formalism_L2_KerInert_WeierstrassScaling_rescale_C__4f802c3acca9
-- name    : P2M_Formalism_L2_KerInert_WeierstrassScaling_rescale_C__4f802c3acca9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:44:45.788367+00:00
-- url     : https://prove2.me/theorems/2c0e061e-a389-5175-aa24-5f17fee88352
-- title:
--   P2 M Formalism L2 Ker Inert Weierstrass Scaling rescale C  4f802c3acca9: P2 M Formalism L2 Ker Inert Weierstrass Scaling rescale C  4f802c3acca9
-- statement:
--   The P2 M Formalism L2 Ker Inert Weierstrass Scaling rescale C  4f802c3acca9 construction uses the P2 M Formalism L2 Ker Inert Weierstrass Scaling rescale C  4f802c3acca9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepDict.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepDict.lean#L39-L44

import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_b3.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMRead
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_e5.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ExistsWittSeriesInverseFormalGroupIso
import Definitions.hex_cc.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsModel
import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDict
import Theorems.hex_13.hex_d7.Thm_P2M_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_rescale_C__9e9413c179be
import Theorems.hex_1b.hex_bd.Thm_P2M_Formalism_L2_Th1_A_WpSh_rescale_C__e9f3bb5ac876
import Theorems.hex_37.hex_6c.Thm_P2M_Formalism_L2_Th1_B_Iso_rescale_C__552e7d8a59d7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WeierstrassScaling
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.KerInert.ParameterChangeLemmas Formalism.L2.KerInert.IntegralOrthonormalChange
variable {p : ℕ} [Fact p.Prime]
variable (ν : ℂ_[p]) (hν : ν ≠ 0)

theorem P2M_Formalism_L2_KerInert_WeierstrassScaling_rescale_C__4f802c3acca9 (c a : ℂ_[p]) : PowerSeries.rescale c (PowerSeries.C a) = PowerSeries.C a := by sorry

alias «Formalism».«L2».«KerInert».«WeierstrassScaling».«rescale_C'» := P2M_Formalism_L2_KerInert_WeierstrassScaling_rescale_C__4f802c3acca9
