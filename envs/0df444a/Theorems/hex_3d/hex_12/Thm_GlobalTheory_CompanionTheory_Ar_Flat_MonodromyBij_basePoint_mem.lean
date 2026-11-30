-- Prove2me | Theorems.hex_3d.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Flat_MonodromyBij_basePoint_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.MonodromyBij.basePoint_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:59:32.556683+00:00
-- url     : https://prove2.me/theorems/3d1264e8-6b5e-503c-944a-54eaba4fd461
-- title:
--   Monodromy Bij: base Point mem
-- statement:
--   The Monodromy Bij construction uses the base Point mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TBijective.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TBijective.lean#L15-L20

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_cc.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.MonodromyBij
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.Regular
open scoped Matrix ComplexOrder

theorem GlobalTheory.CompanionTheory.Ar.Flat.MonodromyBij.basePoint_mem {n a : ℕ} (h : a ≤ n) : basePoint n a ∈ logCover h := by sorry
