-- Prove2me | Theorems.hex_1d.hex_62.Thm_PositivityTheory_RgUd_TP_Desc_Piece_TrI_Ys2_sub
-- name    : PositivityTheory.RgUd.TP.Desc.Piece.TrI.Ys2_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:28:26.931433+00:00
-- url     : https://prove2.me/theorems/1d620899-a929-5298-a73e-bfed0dfcdc96
-- title:
--   Tr I: Ys2 sub
-- statement:
--   The Tr I construction uses the Ys2 sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/OneFormsMapOfFunctorMorphismSmul.lean#L256-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/ClosedOrbitPieces/OneFormsMapOfFunctorMorphismSmul.lean#L256-L269

import Definitions.hex_ac.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_ExistsConj
import Definitions.hex_4b.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_ClosedOrbitPieces_OneFormsMapOfFunctorMorphismSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.PfBern.Frob
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Piece PositivityTheory.RgUd.TP.Desc.Piece.TrI
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.TP.Desc.Piece.Tr PositivityTheory.RgUd.TP.Desc.Piece.PTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
  {Z : Subalgebra k (Matrix (Fin N) (Fin N) k)} {χ : k[X]} {q : ℕ} (D : SData Z χ q) (τ : Fin D.m → ℕ)
variable {D τ}
variable (D τ)
variable {D τ}

theorem PositivityTheory.RgUd.TP.Desc.Piece.TrI.Ys2_sub {x₀ : Matrix (Fin N) (Fin N) k} (hB0 : x₀ ∈ Bz Z) (hχ0 : aeval x₀ χ = 0) {y : Sp k N}
    (hy : y ∈ Ys2 D τ x₀) : y ∈ Bz (Sx D x₀) ×ˢ (Set.univ : Set (Fin N → k)) := by sorry
