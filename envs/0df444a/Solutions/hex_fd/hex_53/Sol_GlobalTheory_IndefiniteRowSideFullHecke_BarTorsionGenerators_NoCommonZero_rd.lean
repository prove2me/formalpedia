-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators.NoCommonZero.rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:57:31.431133+00:00
-- url     : https://prove2.me/submissions/9ffbd243-b7c1-4794-a3e9-745ee0071b67

import Mathlib
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BarTorsionGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H}
namespace GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators
namespace NoCommonZero
theorem _root_.solution {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {s : Set (Rul Xo c)}
    (h : NoCommonZero Xo c σ s) {r : ℕ} (U : Unf Xo c σ r) (k : U.Comp) (x) (hx : x ∈ (U.X k).dom) :
    ∃ f ∈ s, rdU U f k x ≠ 0 := by
  obtain ⟨f, hf, h0⟩ := h (U.un k ⟨x, hx⟩)
  refine ⟨f, hf, ?_⟩
  show (open Classical in if h : x ∈ (U.X k).dom then toC (evR Xo c f (U.un k ⟨x, h⟩)) else 0) ≠ 0
  rw [dif_pos hx]; exact h0
end NoCommonZero
end GlobalTheory.IndefiniteRowSideFullHecke.BarTorsionGenerators
