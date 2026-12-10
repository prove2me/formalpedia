-- Prove2me | Theorems.hex_02.hex_43.Thm_P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_formV_herm__43106ce10ee6
-- name    : P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_formV_herm__43106ce10ee6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T05:48:14.581413+00:00
-- url     : https://prove2.me/theorems/0243cb1d-6117-5bb3-8287-760c4b4ad583
-- title:
--   P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq form V herm  43106ce10ee6: P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq form V herm  43106ce10ee6
-- statement:
--   The P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq form V herm  43106ce10ee6 construction uses the P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq form V herm  43106ce10ee6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/NormOneUnitIdealAlt.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/NormOneUnitIdealAlt.lean#L16-L18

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

theorem P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_formV_herm__43106ce10ee6 (A : ℝ) (n : Type) [Fintype n] (N N' : ℕ) : IsHerm (Ker.formV A n N N') := by sorry

alias «Formalism».«L2».«Ker».«Cd».«PairingIndexBounds».«Eq».«formV_herm'» := P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_formV_herm__43106ce10ee6
