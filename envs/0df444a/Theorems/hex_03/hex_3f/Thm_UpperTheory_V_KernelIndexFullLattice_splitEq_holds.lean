-- Prove2me | Theorems.hex_03.hex_3f.Thm_UpperTheory_V_KernelIndexFullLattice_splitEq_holds
-- name    : UpperTheory.V.KernelIndexFullLattice.splitEq_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:34:55.015277+00:00
-- url     : https://prove2.me/theorems/033f6f22-9f61-5804-bebc-874f0de79a43
-- title:
--   Kernel Index Full Lattice: split Eq holds
-- statement:
--   The Kernel Index Full Lattice construction uses the split Eq holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/SplitEq.lean#L17-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/SplitEq.lean#L17-L54

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_a9.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_InfEmbGrpEq
import Definitions.hex_0e.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_SplitEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global.IdeleGroup

theorem UpperTheory.V.KernelIndexFullLattice.splitEq_holds :
    UpperTheory.V.KernelIndexFullLattice.SplitEq := by sorry
