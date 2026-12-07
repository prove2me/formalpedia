-- Prove2me | Theorems.hex_10.hex_b8.Thm_GlobalTheory_T_norm_eq_of_isRoot_minpoly_unramifiedRootsOfUnityField
-- name    : GlobalTheory.T.norm_eq_of_isRoot_minpoly_unramifiedRootsOfUnityField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:01.356088+00:00
-- url     : https://prove2.me/theorems/10b887e9-d21a-55a2-9abb-c2656dce5034
-- title:
--   T: norm eq of is Root minpoly unramified Roots Of Unity Field
-- statement:
--   The T construction uses the norm eq of is Root minpoly unramified Roots Of Unity Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormEqOfIsRootMinpolyUnramifiedRootsOfUnityFieldStatement.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormEqOfIsRootMinpolyUnramifiedRootsOfUnityFieldStatement.lean#L13-L15

import Mathlib
import Definitions.hex_d4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqOfIsRootMinpolyUnramifiedRootsOfUnityField
import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_09.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqOfIsRootMinpolyUnramifiedRootsOfUnityFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_eq_of_isRoot_minpoly_unramifiedRootsOfUnityField : ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (z z' : Om l),
    Polynomial.aeval z' (minpoly (↥(Kunr l a)) z) = 0 → ‖z'‖ = ‖z‖ := by sorry
