-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SplitOffDetection.IsSplitOff.absNorm_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:43:40.089164+00:00
-- url     : https://prove2.me/submissions/71adc779-acbe-4c92-b577-f2e4f380c331

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplitOffDetection
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.ThetaTrace
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
variable {Xo c U} {P : Ideal (𝓞 E)} {p i : ℕ} {cq : c.F} {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.SplitOffDetection
namespace IsSplitOff
theorem _root_.solution (h : IsSplitOff l P p) : (Ideal.absNorm P : c.F) ≠ 0 := by
  rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
  rintro rfl
  exact h.prime.ne_zero (by exact_mod_cast Ideal.mem_bot.1 h.under)
end IsSplitOff
end GlobalTheory.IndefiniteRowSideFullHecke.SplitOffDetection
