-- Prove2me | Theorems.hex_25.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_comb_sum
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalFrame.comb_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:21:05.837711+00:00
-- url     : https://prove2.me/theorems/2519150e-fd48-5919-bbc7-cad7954bf9ab
-- title:
--   Eval Frame: comb sum
-- statement:
--   The Eval Frame construction uses the comb sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ReduceLatticeCoordsToResidue.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ReduceLatticeCoordsToResidue.lean#L27-L32

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_03.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEmbeddingDualInt
import Definitions.hex_8e.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReduceLatticeCoordsToResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalFrame
variable {Ω : Type} [Field Ω] {Vs : Type} [AddCommGroup Vs] [Module Ω Vs] {R' : Subring Ω} {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalFrame.comb_sum {J : Type} (ℓ : Fin g → Vs) (s : Finset J) (c : J → R') (x : J → Fin g → R') :
    comb ℓ (s.sum fun i : J => c i • x i) = Finset.sum s (fun i : J => (c i : Ω) • comb ℓ (x i)) := by sorry
