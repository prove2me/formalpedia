-- Prove2me | Theorems.hex_18.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mem_regAt_of_codim_one
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.mem_regAt_of_codim_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:56:19.511975+00:00
-- url     : https://prove2.me/theorems/187025bb-bdd0-41a3-934b-f4d1279346e2
-- title:
--   Flat: mem reg At of codim one
-- statement:
--   The Flat construction uses the mem reg At of codim one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemRegAtOfCodimOne.lean#L91-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemRegAtOfCodimOne.lean#L91-L116

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_98.hex_71.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemRangeOfIntegralAtHeightOneOver
import Definitions.hex_ff.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemRegAtOfCodimOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.mem_regAt_of_codim_one : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    [IsLocallyNoetherian X], IsCptGen ξ → NormalCpt ξ → ∀ (p : Cpt ξ) (a : Ω),
    (∀ q : Cpt ξ, q.1 ⤳ p.1 → ringKrullDim (X.presheaf.stalk q.1) = 1 → a ∈ regAt ξ q) →
    a ∈ regAt ξ p := by sorry
