-- Prove2me | Theorems.hex_42.hex_20.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_schur_form
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.schur_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:30:18.960979+00:00
-- url     : https://prove2.me/theorems/42207d7f-0f99-5288-8287-5540cfafcdaa
-- title:
--   GJStandard LCuspidal: schur form
-- statement:
--   The GJStandard LCuspidal construction uses the schur form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L55-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L55-L139

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {K : Subgroup G} (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
include μ hKc hKo

theorem GroundTheory.Automorphic.GJStandardLCuspidal.schur_form {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (B : V →ₗ[ℂ] H)
    (hB : ∀ u, B u = 0 → u = 0)
    (hinv : ∀ x u w, inner ℂ (B (ρ x u)) (B (ρ x w)) = inner ℂ (B u) (B w))
    (R : H →ₗ[ℂ] H) (hR : ∀ x u w, inner ℂ (B (ρ x w)) (R (B (ρ x u))) = inner ℂ (B w) (R (B u)))
    (hirr : ρ.IsIrreducible) (hsm : GroundTheory.Automorphic.IsSmooth ρ)
    (hfd : FiniteDimensional ℂ (fixedVectors ρ K)) (ξ : V) (hξ : ξ ∈ fixedVectors ρ K) (hξ0 : ξ ≠ 0) :
    ∃ c : ℂ, ∀ x, inner ℂ (B ξ) (R (B (ρ x ξ))) = c * inner ℂ (B ξ) (B (ρ x ξ)) := by sorry
