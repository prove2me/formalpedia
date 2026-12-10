-- Prove2me | Theorems.hex_14.hex_5d.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_e2path
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.e2path
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:46:09.797098+00:00
-- url     : https://prove2.me/theorems/145d6ecc-8137-56f5-85f2-5b3f3fa1a9f5
-- title:
--   Eq: e2path
-- statement:
--   The Eq construction uses the e2path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/NormOneUnitIdealAlt.lean#L87-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/NormOneUnitIdealAlt.lean#L87-L103

import Definitions.hex_27.hex_ad.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_Reduction
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
import Definitions.hex_12.hex_46.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdLat
import Definitions.hex_77.hex_c6.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdealAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Cd.Base D cc δ)
variable {B}

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.e2path (hSq : SqP D B.tor) (hTL : Tr0L D B.tor) (hL : B.LatAll) {N N' : ℕ} (hN : Even N) (hN' : Even N')
    (h0 : B.ThZeroMem N N') {L L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} (hLs : SD D L) (hL1 : SD D L₁) (h1 : SD D L') :
    B.thMoved N N' L₁ L' = TaylorLogMetric.Iop D B.tor (TaylorLogMetric.La D B.tor L L') (TaylorLogMetric.La D B.tor L₁ L') (B.thMoved N N' L L') := by sorry
