-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.third_part_iff_bundles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:36:34.922795+00:00
-- url     : https://prove2.me/submissions/128f3569-ae35-4fa1-9cfe-45d9d5e1d200

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) (n₀ : ℕ) (A C c cb : ℝ) :
    PointsLemma D n₀ A C c cb ↔ ∀ X : CData, X.HypC n₀ A C cb → X.ConC c := by
  constructor
  · intro h X hX
    exact h X.I X.b X.lam X.g X.g₀ X.e X.H X.σ X.w X.Hs X.σs X.tens X.μf X.fund X.R X.Re X.h hX.1.1 hX.1.2.1 hX.1.2.2
      hX.2.1 hX.2.2.1 hX.2.2.2
  · intro h I b lam g g₀ e H _ _ _ σ w Hs _ _ _ σs tens μf _ fund R Re hh hS hC hG h1 h2 h3
    exact h { I := I, b := b, lam := lam, g := g, g₀ := g₀, e := e, H := H, σ := σ, w := w, Hs := Hs, σs := σs,
              tens := tens, μf := μf, fund := fund, R := R, Re := Re, h := hh } ⟨⟨hS, hC, hG⟩, h1, h2, h3⟩
end Formalism.MainNotions.BridgeLemma
