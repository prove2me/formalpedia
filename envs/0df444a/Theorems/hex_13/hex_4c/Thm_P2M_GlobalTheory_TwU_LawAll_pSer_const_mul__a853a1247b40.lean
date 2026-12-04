-- Prove2me | Theorems.hex_13.hex_4c.Thm_P2M_GlobalTheory_TwU_LawAll_pSer_const_mul__a853a1247b40
-- name    : P2M_GlobalTheory_TwU_LawAll_pSer_const_mul__a853a1247b40
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:16.149482+00:00
-- url     : https://prove2.me/theorems/134c2cae-fb08-5374-bd3b-a4528d704fd8
-- title:
--   P2 M Global Theory Tw U Law All p Ser const mul  a853a1247b40: P2 M Global Theory Tw U Law All p Ser const mul  a853a1247b40
-- statement:
--   The P2 M Global Theory Tw U Law All p Ser const mul  a853a1247b40 construction uses the P2 M Global Theory Tw U Law All p Ser const mul  a853a1247b40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L120-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L120-L137

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_GlobalTheory_TwU_LawAll_pSer_const_mul__a853a1247b40 (D : D7) {N N' p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) {s : ℂ} (hs : s ∈ TaylorLogMetric.Qbar)
    (G : TaylorLogMetric.VC D N N' → ℂ) :
    TaylorLogMetric.pSer D lam (fun z => s * G z) = MvPowerSeries.C (TaylorLogMetric.lamC lam s) * TaylorLogMetric.pSer D lam G := by sorry

alias «GlobalTheory».«TwU».«LawAll».«pSer_const_mul'» := P2M_GlobalTheory_TwU_LawAll_pSer_const_mul__a853a1247b40
