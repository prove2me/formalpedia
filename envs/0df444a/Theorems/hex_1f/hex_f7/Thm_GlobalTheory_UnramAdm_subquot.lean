-- Prove2me | Theorems.hex_1f.hex_f7.Thm_GlobalTheory_UnramAdm_subquot
-- name    : GlobalTheory.UnramAdm.subquot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:55.304056+00:00
-- url     : https://prove2.me/theorems/1ff7eea0-0971-5df6-ab2e-c9e409d4bc93
-- title:
--   Unram Adm: subquot
-- statement:
--   The Unram Adm construction uses the subquot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleQuotientOfFullRepresentation.lean#L312-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleQuotientOfFullRepresentation.lean#L312-L328

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
open GlobalTheory.AdmClasses
variable {O G : Type} [CommRing O] [Group G]
  {Ad : ∀ (M : Type) [AddCommGroup M] [Module O M], Representation O G M → Prop}

theorem GlobalTheory.UnramAdm.subquot (h : ClosedClass Ad) {M M' N : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
    [AddCommGroup N] [Module O N] (π : Representation O G M) (π' : Representation O G M') (f : N →ₗ[O] M')
    (q : N →ₗ[O] M) (hs : ∀ g x, ∃ y, f y = π' g (f x) ∧ q y = π g (q x)) (hk : ∀ x, f x = 0 → q x = 0)
    (hq : Function.Surjective q) (h' : Ad M' π') : Ad M π := by sorry
