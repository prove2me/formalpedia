-- Prove2me | Theorems.hex_3b.hex_e9.Thm_GlobalTheory_PsiOp_expL_apply
-- name    : GlobalTheory.PsiOp.expL_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:33:11.569474+00:00
-- url     : https://prove2.me/theorems/3be9f237-da19-564f-b11a-93366c3be6ba
-- title:
--   Psi Op: exp L apply
-- statement:
--   The Psi Op construction uses the exp L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorRingPsiOperatorExistsOfGood.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachFunctorRingPsiOperatorExistsOfGood.lean#L32-L32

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

theorem GlobalTheory.PsiOp.expL_apply (c : Fin l → R) : (expL φ u l c : R) = ∑ j : Fin l, u ^ (j : ℕ) * φ (c j) := by sorry
