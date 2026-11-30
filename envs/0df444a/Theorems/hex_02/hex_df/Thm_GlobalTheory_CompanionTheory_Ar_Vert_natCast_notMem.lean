-- Prove2me | Theorems.hex_02.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Vert_natCast_notMem
-- name    : GlobalTheory.CompanionTheory.Ar.Vert.natCast_notMem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:54:55.494656+00:00
-- url     : https://prove2.me/theorems/02df85a1-2da7-52af-ab82-6e5fbb36f878
-- title:
--   Vert: nat Cast not Mem
-- statement:
--   The Vert construction uses the nat Cast not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L59-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L59-L69

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Vert.natCast_notMem [CharZero Ω] (S : Subring Ω) (M : Ideal (satQ S)) (hM : M.IsMaximal) (n : ℕ) (hn : n ≠ 0) :
    (n : satQ S) ∉ M := by sorry
