-- Prove2me | Theorems.hex_2b.hex_db.Thm_GlobalTheory_RegType_series_of_isSubquotient
-- name    : GlobalTheory.RegType.series_of_isSubquotient
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:46:49.302583+00:00
-- url     : https://prove2.me/theorems/2bdbdd3e-dc2f-5a35-b2ed-cffd3cac3e6f
-- title:
--   Reg Type: series of is Subquotient
-- statement:
--   The Reg Type construction uses the series of is Subquotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfIsSubquotient.lean#L412-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfIsSubquotient.lean#L412-L420

import Mathlib
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Definitions.hex_04.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentMulOfMapsToParabolicInduction
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_d4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroSupercuspidalCuspidalModule
import Definitions.hex_c2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationUnitsMapEqOne
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_ad.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfIsSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RegType
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys GlobalTheory.SerSys.Prod Formalism.MainNotions.ArithmeticCylinders TensorProduct GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
open GlobalTheory.SmGL GlobalTheory.PRep

theorem GlobalTheory.RegType.series_of_isSubquotient (S : Sys g) {s N : ℕ} {d : Fin s → ℕ} {X : Fin s → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] (e : (Σ a, Fin (d a)) ≃ Fin N)
    (σ : ∀ i, Representation ℂ (GL (Fin (d i)) ℚ_[g]) (X i)) {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin N) ℚ_[g]) V} (h : IsSubquotient π (multiProd e σ)) (F : (ZMod g)[X])
    (hF : Has S π F) : ∃ f : Fin s → (ZMod g)[X], (∀ i, Has S (σ i) (f i)) ∧ F = ∏ i, f i := by sorry
