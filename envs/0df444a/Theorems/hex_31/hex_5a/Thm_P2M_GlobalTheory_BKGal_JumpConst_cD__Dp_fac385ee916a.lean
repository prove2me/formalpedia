-- Prove2me | Theorems.hex_31.hex_5a.Thm_P2M_GlobalTheory_BKGal_JumpConst_cD__Dp_fac385ee916a
-- name    : P2M_GlobalTheory_BKGal_JumpConst_cD__Dp_fac385ee916a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:25.211848+00:00
-- url     : https://prove2.me/theorems/315ad632-1be9-5eaa-be70-614dccea93c7
-- title:
--   P2 M Global Theory BKGal Jump Const c D  Dp fac385ee916a: P2 M Global Theory BKGal Jump Const c D  Dp fac385ee916a
-- statement:
--   The P2 M Global Theory BKGal Jump Const c D  Dp fac385ee916a construction uses the P2 M Global Theory BKGal Jump Const c D  Dp fac385ee916a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusActionConstantsGaloisComm.lean#L251-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusActionConstantsGaloisComm.lean#L251-L258

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_16.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionConstantsGaloisComm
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
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpConst
variable {l : ℕ} [hl : Fact l.Prime]
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
variable {O}

theorem P2M_GlobalTheory_BKGal_JumpConst_cD__Dp_fac385ee916a {Pl : LocPrime l} {AI : LocAinf l Pl} (Td : LocTied l Pl AI) (g : GQ l) (b : Per.BdRp l) :
    GlobalTheory.BKGal.JumpDR.cD Td (Per.σDp g b) = Pl.actQdR g (GlobalTheory.BKGal.JumpDR.cD Td b) := by sorry

alias «GlobalTheory».«BKGal».«JumpConst».«cD_σDp» := P2M_GlobalTheory_BKGal_JumpConst_cD__Dp_fac385ee916a
