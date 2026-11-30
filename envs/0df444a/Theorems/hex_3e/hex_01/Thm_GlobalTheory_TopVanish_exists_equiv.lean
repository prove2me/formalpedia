-- Prove2me | Theorems.hex_3e.hex_01.Thm_GlobalTheory_TopVanish_exists_equiv
-- name    : GlobalTheory.TopVanish.exists_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:02:53.175452+00:00
-- url     : https://prove2.me/theorems/3e01b4c1-4968-5145-b802-dabd5eb76030
-- title:
--   Top Vanish: exists equiv
-- statement:
--   The Top Vanish construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L72-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L72-L104

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_89.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZeroStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep GoodO)
open GlobalTheory GlobalTheory.TopVanish

theorem GlobalTheory.TopVanish.exists_equiv {O T N : Type} [CommRing O] [AddCommGroup T] [Module O T] [AddCommGroup N] [Module O N]
    {lam : O} (q : T →ₗ[O] N) (hq : Function.Surjective q) (hk : KerIs lam q) :
    ∃ E : (T ⊗[O] (O ⧸ Ideal.span {lam})) ≃ₗ[O] N, (∀ x, E (x ⊗ₜ 1) = q x) ∧
      ∀ y : T ⊗[O] (O ⧸ Ideal.span {lam}), ∃ x, y = x ⊗ₜ 1 := by sorry
