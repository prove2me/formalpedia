-- Prove2me | Theorems.hex_3b.hex_42.Thm_UpperTheory_V_KernelIndexFullLattice_cmpEquiv_holds
-- name    : UpperTheory.V.KernelIndexFullLattice.cmpEquiv_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:45:11.415477+00:00
-- url     : https://prove2.me/theorems/3b42de7c-d4dc-50f0-946e-ef35ba0b99e9
-- title:
--   Kernel Index Full Lattice: cmp Equiv holds
-- statement:
--   The Kernel Index Full Lattice construction uses the cmp Equiv holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/CmpEquiv.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/CmpEquiv.lean#L7-L21

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_22.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_LiftCmp
import Definitions.hex_72.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_CmpEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.DiscSpec
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum

theorem UpperTheory.V.KernelIndexFullLattice.cmpEquiv_holds :
    UpperTheory.V.KernelIndexFullLattice.CmpEquiv := by sorry
