-- Prove2me | Theorems.hex_24.hex_b8.Thm_P2M_GlobalTheory_TwU_LawAll_SA_C_mul__e87ae3b0a3d1
-- name    : P2M_GlobalTheory_TwU_LawAll_SA_C_mul__e87ae3b0a3d1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:43:41.666597+00:00
-- url     : https://prove2.me/theorems/24b8b1e4-87ec-5792-b56f-6536ba2e7129
-- title:
--   P2 M Global Theory Tw U Law All SA C mul  e87ae3b0a3d1: P2 M Global Theory Tw U Law All SA C mul  e87ae3b0a3d1
-- statement:
--   The P2 M Global Theory Tw U Law All SA C mul  e87ae3b0a3d1 construction uses the P2 M Global Theory Tw U Law All SA C mul  e87ae3b0a3d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L240-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IteratedFDerivConstSmulOfNe.lean#L240-L242

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc] (j : ℕ)
  (A : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))

theorem P2M_GlobalTheory_TwU_LawAll_SA_C_mul__e87ae3b0a3d1 (a : Kc) (f : MvPowerSeries (X.ZA j) Kc) :
    SA X Kc j A (MvPowerSeries.C a * f) = MvPowerSeries.C a * SA X Kc j A f := by sorry

alias «GlobalTheory».«TwU».«LawAll».«SA_C_mul'» := P2M_GlobalTheory_TwU_LawAll_SA_C_mul__e87ae3b0a3d1
