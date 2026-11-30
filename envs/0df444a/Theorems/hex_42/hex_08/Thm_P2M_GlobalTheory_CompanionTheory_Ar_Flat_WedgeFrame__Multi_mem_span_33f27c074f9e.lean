-- Prove2me | Theorems.hex_42.hex_08.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame__Multi_mem_span_33f27c074f9e
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame__Multi_mem_span_33f27c074f9e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:26:32.392229+00:00
-- url     : https://prove2.me/theorems/4208e67b-515c-41f7-bdef-d75d775eddbe
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Wedge Frame  Multi mem span 33f27c074f9e: P2 M Global Theory Companion Theory Ar Flat Wedge Frame  Multi mem span 33f27c074f9e
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Wedge Frame  Multi mem span 33f27c074f9e construction uses the P2 M Global Theory Companion Theory Ar Flat Wedge Frame  Multi mem span 33f27c074f9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLatticeGenerator.lean#L34-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLatticeGenerator.lean#L34-L67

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame__Multi_mem_span_33f27c074f9e {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] (R : Subring Ω) {r : ℕ} (b c : Fin r → E)
    (hc : ∀ i, c i ∈ Submodule.span R (Set.range b)) :
    exteriorPower.ιMulti Ω r c ∈ Submodule.span R {exteriorPower.ιMulti Ω r b} := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«WedgeFrame».«ιMulti_mem_span» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_WedgeFrame__Multi_mem_span_33f27c074f9e
