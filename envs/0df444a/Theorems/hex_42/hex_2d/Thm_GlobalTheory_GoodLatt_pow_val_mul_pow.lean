-- Prove2me | Theorems.hex_42.hex_2d.Thm_GlobalTheory_GoodLatt_pow_val_mul_pow
-- name    : GlobalTheory.GoodLatt.pow_val_mul_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:22:18.465367+00:00
-- url     : https://prove2.me/theorems/422d358c-d281-5916-9d96-17930c43b08e
-- title:
--   Good Latt: pow val mul pow
-- statement:
--   The Good Latt construction uses the pow val mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTameFieldGoodLatticePotentiallyCrystalline.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTameFieldGoodLatticePotentiallyCrystalline.lean#L104-L107

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_3f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaCharactersPowersOfOmegaStatement
import Definitions.hex_1f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriodsStatement
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_45.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InerDecomp
import Definitions.hex_b3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobStableInertiaThrough
import Definitions.hex_da.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaQlLeInertiaOfFiniteExtensionStatement
import Definitions.hex_66.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaConjMemStatement
import Definitions.hex_4a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobInvMulMemInerStatement
import Definitions.hex_53.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTameFieldGoodLatticePotentiallyCrystalline
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GoodLatt

theorem GlobalTheory.GoodLatt.pow_val_mul_pow {M : Type} [Monoid M] {e : ℕ} [NeZero e] (w : M) (hw : w ^ e = 1) (l k : ℕ)
    (x : ZMod e) : w ^ ((l : ZMod e) ^ k * x).val = (w ^ x.val) ^ (l ^ k) := by sorry
