-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.IsCoord.carries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:50:02.034545+00:00
-- url     : https://prove2.me/submissions/c81c732d-8614-486c-a51a-abd94cac8575

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_9c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordAtConstMulIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.Cartier
open GlobalTheory.ShFam.Descent GlobalTheory.FlatLine
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Z : Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
namespace GlobalTheory.ShFam.Pad
namespace IsCoord
theorem _root_.solution {k : Type} [Field k] {φ : c.F →+* k} {x : Sp k ⟶ Z.X} {p : Sp k ⟶ Y.Y.X} {g : EigFrame Z φ x}
    {n : Letter Dw → ℤ} {σ : Y.Y.Fn} {a : k} (h : IsCoord Y p g n σ a) : Y.Carries p g := by
  obtain ⟨y, ψ, φ₁, f, t, t', -, h1, h2, h3, -⟩ := h
  exact ⟨y, ψ, φ₁, f, t, t', h1, h2, h3⟩
end IsCoord
end GlobalTheory.ShFam.Pad
