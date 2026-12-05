-- Prove2me | Theorems.hex_3f.hex_dd.Thm_GlobalTheory_WildUnipotent_exists_pow_sub_one_eq
-- name    : GlobalTheory.WildUnipotent.exists_pow_sub_one_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:47:59.295641+00:00
-- url     : https://prove2.me/theorems/3fdddb0f-3e99-5ca5-b3c4-2c5821a01865
-- title:
--   Wild Unipotent: exists pow sub one eq
-- statement:
--   The Wild Unipotent construction uses the exists pow sub one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowSubOneEq.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsPowSubOneEq.lean#L11-L28

import Mathlib
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_f6.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildEqOneOfCharpolyUnipotentModL
import Definitions.hex_57.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildInertiaKilledByAdditiveLocallyConstant
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSubOneEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.WildUnipotent
open Polynomial

theorem GlobalTheory.WildUnipotent.exists_pow_sub_one_eq {O : Type} [CommRing O] {n l : ℕ} (hl : l.Prime) (u : Matrix (Fin n) (Fin n) O)
    (hu : u.charpoly = (X - 1) ^ n) (M : ℕ) :
    ∃ c : Matrix (Fin n) (Fin n) O, u ^ (l ^ (n + M)) - 1 = ((l : O) ^ (M + 1)) • c := by sorry
