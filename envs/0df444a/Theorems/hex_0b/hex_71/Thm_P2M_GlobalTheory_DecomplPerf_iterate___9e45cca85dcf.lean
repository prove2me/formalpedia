-- Prove2me | Theorems.hex_0b.hex_71.Thm_P2M_GlobalTheory_DecomplPerf_iterate___9e45cca85dcf
-- name    : P2M_GlobalTheory_DecomplPerf_iterate___9e45cca85dcf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:33.587522+00:00
-- url     : https://prove2.me/theorems/0b715799-af28-5339-8bdf-a94ebb9d1b0d
-- title:
--   P2 M Global Theory Decompl Perf iterate   9e45cca85dcf: P2 M Global Theory Decompl Perf iterate   9e45cca85dcf
-- statement:
--   The P2 M Global Theory Decompl Perf iterate   9e45cca85dcf construction uses the P2 M Global Theory Decompl Perf iterate   9e45cca85dcf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerEpsilonRootsMemFrobeniusPerfectionMod.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerEpsilonRootsMemFrobeniusPerfectionMod.lean#L70-L74

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_27.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleEmbeddingFrobeniusGaloisCompat
import Definitions.hex_f5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerEpsilonRootsMemFrobeniusPerfectionMod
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
noncomputable section
open GlobalTheory GlobalTheory.DecomplPerf
variable {U E R : Type} [CommRing U] [CommRing E] [CommRing R] (p : ℕ) (τ : U →* R)
  (φ : R →+* R) (io : E →+* R) (ψ : E → E)

theorem P2M_GlobalTheory_DecomplPerf_iterate___9e45cca85dcf (hφ : ∀ u, φ (τ u) = τ (u ^ p)) (n : ℕ) (u : U) :
    φ^[n] (τ u) = τ (u ^ p ^ n) := by sorry

alias «GlobalTheory».«DecomplPerf».«iterate_τ» := P2M_GlobalTheory_DecomplPerf_iterate___9e45cca85dcf
