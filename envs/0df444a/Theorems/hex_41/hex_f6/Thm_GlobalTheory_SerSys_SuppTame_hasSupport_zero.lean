-- Prove2me | Theorems.hex_41.hex_f6.Thm_GlobalTheory_SerSys_SuppTame_hasSupport_zero
-- name    : GlobalTheory.SerSys.SuppTame.hasSupport_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:52:23.261598+00:00
-- url     : https://prove2.me/theorems/41f66f26-ab24-5095-be92-d9a84c005198
-- title:
--   Supp Tame: has Support zero
-- statement:
--   The Supp Tame construction uses the has Support zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameSupportCompatible.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameSupportCompatible.lean#L43-L56

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_d6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalOfIsSubquotient
import Definitions.hex_c2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationUnitsMapEqOne
import Definitions.hex_f9.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtTensorTwistApply
import Definitions.hex_ce.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientComp
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffTendsto
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSupportCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.SuppTame
open GlobalTheory.LocGL

theorem GlobalTheory.SerSys.SuppTame.hasSupport_zero (hZ : GlobalTheory.Published.ZelevinskyPolynomialRing) {g : ℕ} [Fact g.Prime] {V : Type}
    [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin 0) ℚ_[g]) V) (hs : GlobalTheory.PRep.IsSmooth π)
    (hi : π.IsIrreducible) : HasSupport π (0 : Multiset (IrrGL ℚ_[g])) := by sorry
