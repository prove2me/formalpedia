-- Prove2me | Theorems.hex_3b.hex_ed.Thm_P2M_GlobalTheory_MemLoc_PhiXiUnit__A_tm_root_6bb79a2a3d52
-- name    : P2M_GlobalTheory_MemLoc_PhiXiUnit__A_tm_root_6bb79a2a3d52
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:22.719519+00:00
-- url     : https://prove2.me/theorems/3bed4ee8-8af1-5346-a445-65a1ab2c003c
-- title:
--   P2 M Global Theory Mem Loc Phi Xi Unit  A tm root 6bb79a2a3d52: P2 M Global Theory Mem Loc Phi Xi Unit  A tm root 6bb79a2a3d52
-- statement:
--   The P2 M Global Theory Mem Loc Phi Xi Unit  A tm root 6bb79a2a3d52 construction uses the P2 M Global Theory Mem Loc Phi Xi Unit  A tm root 6bb79a2a3d52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobXiDivPrimeUnitTendstoOne.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobXiDivPrimeUnitTendstoOne.lean#L29-L31

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_89.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveTiltedRootOfUnityLocalPeriodRingsDataStatement
import Definitions.hex_a1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLogTeichmullerAcrisEqMuMulUnitStatement
import Definitions.hex_06.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisLogTeichmullerUniqueGaloisFrobeniusBdRStatement
import Definitions.hex_06.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFontaineTEqMulStatement
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobXiDivPrimeUnitTendstoOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiXiUnit
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_PhiXiUnit__A_tm_root_6bb79a2a3d52 (e : Per.Fl l) :
    Per.φA l (Per.tm ((frobeniusEquiv (Per.Fl l) l).symm e)) = Per.tm e := by sorry

alias «GlobalTheory».«MemLoc».«PhiXiUnit».«φA_tm_root» := P2M_GlobalTheory_MemLoc_PhiXiUnit__A_tm_root_6bb79a2a3d52
