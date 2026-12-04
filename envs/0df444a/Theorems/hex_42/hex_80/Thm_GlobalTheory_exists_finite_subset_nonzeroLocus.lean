-- Prove2me | Theorems.hex_42.hex_80.Thm_GlobalTheory_exists_finite_subset_nonzeroLocus
-- name    : GlobalTheory.exists_finite_subset_nonzeroLocus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:43:14.083299+00:00
-- url     : https://prove2.me/theorems/4280ac32-959c-5c74-b54d-b571363d1e8a
-- title:
--   Global Theory: exists finite subset nonzero Locus
-- statement:
--   The Global Theory construction uses the exists finite subset nonzero Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L417-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L417-L435

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} {k : Type v} [Field k] [Infinite k] [Algebra k Γ(X, ⊤)]

theorem GlobalTheory.exists_finite_subset_nonzeroLocus {W : Type*} [AddCommGroup W] [Module k W]
    (φ : W →ₛₗ[algebraMap k Γ(X, ⊤)] L.Sec) {S : Set X} (hS : S.Finite)
    (h : ∀ x ∈ S, ∃ w, x ∈ nonzeroLocus (φ w)) : ∃ w, S ⊆ nonzeroLocus (φ w) := by sorry
