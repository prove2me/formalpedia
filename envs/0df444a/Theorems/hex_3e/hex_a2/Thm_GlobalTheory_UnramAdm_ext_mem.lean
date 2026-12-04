-- Prove2me | Theorems.hex_3e.hex_a2.Thm_GlobalTheory_UnramAdm_ext_mem
-- name    : GlobalTheory.UnramAdm.ext_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:50.174939+00:00
-- url     : https://prove2.me/theorems/3ea29c42-c620-59d1-a261-1f2de2ff36fd
-- title:
--   Unram Adm: ext mem
-- statement:
--   The Unram Adm construction uses the ext mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleQuotientOfFullRepresentation.lean#L330-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleQuotientOfFullRepresentation.lean#L330-L373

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

theorem GlobalTheory.UnramAdm.ext_mem [IsDomain O] [TopologicalSpace G] (h : ClosedClass Ad) {M : Type} [AddCommGroup M] [Module O M]
    (π : Representation O G M) (hπ : ∀ g m, π g m = m) {b c : O} (hb : ∀ m : M, b • m = 0) (hbc : b ∣ c) (hc : c ≠ 0)
    (z : ↥(Z1 π ⊤)) (χ μ : G →* Oˣ) (w : G → O) (hw : ∀ g, (μ g : O) = 1 + c * w g) (ξ : M)
    (hz : ∀ g, (z : G → M) g = w g • ξ) (h1 : Ad _ (twistRep π χ))
    (h2 : Ad _ (scalRep (O ⧸ Ideal.span {c ^ 2}) (χ * 1))) (h3 : Ad _ (scalRep (O ⧸ Ideal.span {c ^ 2}) (χ * μ))) :
    Ad _ (twistRep (extRep π hb z) χ) := by sorry
