-- Prove2me | Theorems.hex_14.hex_5e.Thm_P2M_GlobalTheory_PsiOp_psi__mul_5f55adc0671e
-- name    : P2M_GlobalTheory_PsiOp_psi__mul_5f55adc0671e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:49:36.175036+00:00
-- url     : https://prove2.me/theorems/145ecbec-ae7d-5563-bf08-6d814ba9b1fd
-- title:
--   P2 M Global Theory Psi Op psi  mul 5f55adc0671e: P2 M Global Theory Psi Op psi  mul 5f55adc0671e
-- statement:
--   The P2 M Global Theory Psi Op psi  mul 5f55adc0671e construction uses the P2 M Global Theory Psi Op psi  mul 5f55adc0671e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorRingPsiOperatorExistsOfGood.lean#L181-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorRingPsiOperatorExistsOfGood.lean#L181-L182

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_38.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRingFreeOverFrobeniusImageStatement
import Definitions.hex_9d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFunctorRingPsiOperatorExistsOfGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.PsiOp
variable {R : Type} [CommRing R] (φ : R →+* R) (u : R) (l : ℕ)
variable {φ u l}
variable (hex : ∀ x : R, ∃! c : Fin l → R, x = ∑ j : Fin l, u ^ (j : ℕ) * φ (c j))

theorem P2M_GlobalTheory_PsiOp_psi__mul_5f55adc0671e [NeZero l] (a x : R) : psi hex (φ a * x) = a * psi hex x := by sorry

alias «GlobalTheory».«PsiOp».«psi_φmul» := P2M_GlobalTheory_PsiOp_psi__mul_5f55adc0671e
