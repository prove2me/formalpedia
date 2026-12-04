-- Prove2me | Theorems.hex_3b.hex_b1.Thm_GlobalTheory_DecomplDense_exists_inPerf_near
-- name    : GlobalTheory.DecomplDense.exists_inPerf_near
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:40:43.813554+00:00
-- url     : https://prove2.me/theorems/3bb160ad-fe11-59bd-9015-2888744cd566
-- title:
--   Decompl Dense: exists in Perf near
-- statement:
--   The Decompl Dense construction uses the exists in Perf near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisFixedTensorWittApproxFrobeniusPerfection.lean#L72-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisFixedTensorWittApproxFrobeniusPerfection.lean#L72-L85

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleEmbeddingFrobeniusGaloisCompatStatement
import Definitions.hex_11.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantApproxByEpsilonRootsClosureStatement
import Definitions.hex_ac.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerEpsilonRootsMemFrobeniusPerfectionModStatement
import Definitions.hex_ac.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittApproxFrobeniusPerfection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Decompl
open scoped TensorProduct
open GlobalTheory GlobalTheory.DecomplDense
variable {E R : Type} [CommRing E] [CommRing R] (ι : E →+* R) (φ : R →+* R) (p : ℕ)
variable {ι φ p}

theorem GlobalTheory.DecomplDense.exists_inPerf_near {A : Type} [CommRing A] {j : A →+* R} {t : R}
    (hφ : ∀ e, ∃ e', φ (ι e) = ι e') {τ : E} (hτ : IsUnit τ) (ht : ι τ = t) {N m : ℕ} {y y1 : R}
    (h1 : InPerf ι φ p y1) (h2 : Near j p t (N + m) (t ^ N * y - y1)) :
    ∃ y0, InPerf ι φ p y0 ∧ Near j p t m (y - y0) := by sorry
