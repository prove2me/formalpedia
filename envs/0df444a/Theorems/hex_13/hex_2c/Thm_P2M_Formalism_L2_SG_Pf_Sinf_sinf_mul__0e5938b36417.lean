-- Prove2me | Theorems.hex_13.hex_2c.Thm_P2M_Formalism_L2_SG_Pf_Sinf_sinf_mul__0e5938b36417
-- name    : P2M_Formalism_L2_SG_Pf_Sinf_sinf_mul__0e5938b36417
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:07:12.045476+00:00
-- url     : https://prove2.me/theorems/132cd663-4391-510f-b787-5401763ffb24
-- title:
--   P2 M Formalism L2 SG Pf Sinf sinf mul  0e5938b36417: P2 M Formalism L2 SG Pf Sinf sinf mul  0e5938b36417
-- statement:
--   The P2 M Formalism L2 SG Pf Sinf sinf mul  0e5938b36417 construction uses the P2 M Formalism L2 SG Pf Sinf sinf mul  0e5938b36417 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RightInvOfLattice.lean#L183-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/RightInvOfLattice.lean#L183-L184

import Mathlib
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_a0.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsMulRightInvariantOfLattice
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_b6.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPfSteps
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure NumberField Topology Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped ENNReal Pointwise
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Sinf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem P2M_Formalism_L2_SG_Pf_Sinf_sinf_mul__0e5938b36417 {a b : X.B.I.Ginf} (ha : a ∈ X.SinfU u) (hb : b ∈ X.SinfU u) : a * b ∈ X.SinfU u := by sorry

alias «Formalism».«L2».«SG».«Pf».«Sinf».«sinf_mul'» := P2M_Formalism_L2_SG_Pf_Sinf_sinf_mul__0e5938b36417
