-- Prove2me | Theorems.hex_42.hex_db.Thm_P2M_GlobalTheory_JacMinCuspGL_isCuspidal_jac__inr_8bd6afc242ab
-- name    : P2M_GlobalTheory_JacMinCuspGL_isCuspidal_jac__inr_8bd6afc242ab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:40:13.015484+00:00
-- url     : https://prove2.me/theorems/42dbd269-b4fc-5da3-812b-e8149ae4bcef
-- title:
--   P2 M Global Theory Jac Min Cusp GL is Cuspidal jac  inr 8bd6afc242ab: P2 M Global Theory Jac Min Cusp GL is Cuspidal jac  inr 8bd6afc242ab
-- statement:
--   The P2 M Global Theory Jac Min Cusp GL is Cuspidal jac  inr 8bd6afc242ab construction uses the P2 M Global Theory Jac Min Cusp GL is Cuspidal jac  inr 8bd6afc242ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalJacquetModuleSecondBlockOfVanishing.lean#L14-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCuspidalJacquetModuleSecondBlockOfVanishing.lean#L14-L90

import Mathlib
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_a2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalOfJacquetMin
import Definitions.hex_9e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalJacquetModuleSecondBlockOfVanishing
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Topology
open GlobalTheory GlobalTheory.JacMinCuspGL
open GlobalTheory.SmGL.CuspMax GlobalTheory.JacMinCusp Matrix

theorem P2M_GlobalTheory_JacMinCuspGL_isCuspidal_jac__inr_8bd6afc242ab : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (a b n : ℕ) (h : a + b = n) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π →
    (∀ (r t : ℕ) (h' : r + t = n), 0 < t → t < b → Subsingleton (Jacquet π (unipRad k (two (stdSum h'))))) →
    IsCuspidal (k := k) (n := Fin b) ((jac₂ (stdSum h) π).comp (MonoidHom.inr (GL (Fin a) k) (GL (Fin b) k))) := by sorry

alias «GlobalTheory».«JacMinCuspGL».«isCuspidal_jac₂_inr» := P2M_GlobalTheory_JacMinCuspGL_isCuspidal_jac__inr_8bd6afc242ab
