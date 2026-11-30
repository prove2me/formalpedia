-- Prove2me | Theorems.hex_07.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_inFibre_unique
-- name    : GlobalTheory.CompanionTheory.Ar.inFibre_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:30:02.528001+00:00
-- url     : https://prove2.me/theorems/07510ee2-f22b-54a7-8d8a-ca7e3f8dacac
-- title:
--   Ar: in Fibre unique
-- statement:
--   The Ar construction uses the in Fibre unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NotInFibreOfIsUnit.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NotInFibreOfIsUnit.lean#L29-L39

import Mathlib
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_5b.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NotInFibreOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.inFibre_unique {q : Cpt ξ} {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (h : InFibre ξ p q)
    (h' : InFibre ξ p' q) : p' = p := by sorry
