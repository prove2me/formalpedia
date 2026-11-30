-- Prove2me | Theorems.hex_28.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mem_regAt_genPt_of_isCptGen
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.mem_regAt_genPt_of_isCptGen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:35:18.405953+00:00
-- url     : https://prove2.me/theorems/2888b14b-fa38-4e56-bc97-aa87624f15c8
-- title:
--   Flat: mem reg At gen Pt of is Cpt Gen
-- statement:
--   The Flat construction uses the mem reg At gen Pt of is Cpt Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineLatticeGenericSections.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineLatticeGenericSections.lean#L8-L15

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_e3.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularEverywhereIsIntegralStatement
import Definitions.hex_c0.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSections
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

theorem GlobalTheory.CompanionTheory.Ar.Flat.mem_regAt_genPt_of_isCptGen {X : Scheme.{0}} {Ω : Type} [Field Ω]
    {ξ : Spec (CommRingCat.of Ω) ⟶ X} (h : IsCptGen ξ) (a : Ω) :
    a ∈ regAt ξ ⟨genPt ξ, specializes_refl _⟩ := by sorry
