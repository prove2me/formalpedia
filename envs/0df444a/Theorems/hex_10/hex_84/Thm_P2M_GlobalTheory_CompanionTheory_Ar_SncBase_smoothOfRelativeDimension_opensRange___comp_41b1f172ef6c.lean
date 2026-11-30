-- Prove2me | Theorems.hex_10.hex_84.Thm_P2M_GlobalTheory_CompanionTheory_Ar_SncBase_smoothOfRelativeDimension_opensRange___comp_41b1f172ef6c
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_SncBase_smoothOfRelativeDimension_opensRange___comp_41b1f172ef6c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:23.954806+00:00
-- url     : https://prove2.me/theorems/1084d72d-eb41-582e-a43f-b7de446c3ca1
-- title:
--   P2 M Global Theory Companion Theory Ar Snc Base smooth Of Relative Dimension opens Range   comp 41b1f172ef6c: P2 M Global Theory Companion Theory Ar Snc Base smooth Of Relative Dimension opens Range
-- statement:
--   The P2 M Global Theory Companion Theory Ar Snc Base smooth Of Relative Dimension opens Range   comp 41b1f172ef6c construction uses the P2 M Global Theory Companion Theory Ar Snc Base smooth Of Relative Dimension opens Range   comp 41b1f172ef6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothOpenImmersionRange.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothOpenImmersionRange.lean#L10-L17

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_29.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothOpenImmersionRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase

theorem P2M_GlobalTheory_CompanionTheory_Ar_SncBase_smoothOfRelativeDimension_opensRange___comp_41b1f172ef6c
    (A B T : Scheme.{0}) (j : A ⟶ B) [IsOpenImmersion j] (g : B ⟶ T) (n : ℕ)
    (h : SmoothOfRelativeDimension n (j ≫ g)) :
    SmoothOfRelativeDimension n (j.opensRange.ι ≫ g) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«SncBase».«smoothOfRelativeDimension_opensRange_ι_comp» := P2M_GlobalTheory_CompanionTheory_Ar_SncBase_smoothOfRelativeDimension_opensRange___comp_41b1f172ef6c
