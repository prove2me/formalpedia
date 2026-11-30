-- Prove2me | Theorems.hex_44.hex_c3.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_eq_span__Multi_9bf8c640fe2d
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_eq_span__Multi_9bf8c640fe2d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:21:34.562287+00:00
-- url     : https://prove2.me/theorems/44c37775-77cb-43b8-8d73-6b1923fff162
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Wedge Frame wedge eq span  Multi 9bf8c640fe2d: P2 M Global Theory Companion Theory Ar Flat Wedge Frame wedge eq span  Multi 9bf8c640fe2d
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Wedge Frame wedge eq span  Multi 9bf8c640fe2d construction uses the P2 M Global Theory Companion Theory Ar Flat Wedge Frame wedge eq span  Multi 9bf8c640fe2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLatticeGenerator.lean#L69-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLatticeGenerator.lean#L69-L76

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_48.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLatticeGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_eq_span__Multi_9bf8c640fe2d : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (L : Lat ξ E) (r : ℕ) (b : Fin r → E) (p : Cpt ξ), L.IsFrameAt b p → L.wedge r p = Submodule.span (regAt ξ p) {exteriorPower.ιMulti Ω r b} ∧ exteriorPower.ιMulti Ω r b ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«WedgeFrame».«wedge_eq_span_ιMulti» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame_wedge_eq_span__Multi_9bf8c640fe2d
