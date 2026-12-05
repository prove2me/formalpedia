-- Prove2me | solution 1 for GlobalTheory.T.eventually_le_of_smallSectionLogCountUpperBound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:23:28.315639+00:00
-- url     : https://prove2.me/submissions/adecc518-e6d7-4382-b1a5-9ab4af6718ab

import Mathlib
import Definitions.hex_a3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLeOfSmallSectionLogCountUpperBound
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_08.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyLeOfSmallSectionLogCountUpperBoundStatement
import Theorems.hex_fa.hex_ad.Thm_GlobalTheory_HSNefAsymp_eventually_le_of_bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : ℕ) (u β g : ℕ → ℝ) (a γ : ℝ), (∀ m, 0 ≤ β m) → (∀ m, 0 ≤ g m) → Tendsto (fun m : ℕ => β m / (m : ℝ) ^ (D + 1)) atTop (𝓝 a) → Tendsto (fun m : ℕ => g m / (m : ℝ) ^ D) atTop (𝓝 γ) → (∀ m q, 3 ≤ q → u m ≤ bound D q (β m) (g m)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, u m ≤ (a / (D + 1).factorial + ε) * (m : ℝ) ^ (D + 1) := by
  first | exact @GlobalTheory.HSNefAsymp.eventually_le_of_bound | exact GlobalTheory.HSNefAsymp.eventually_le_of_bound | (intros; apply GlobalTheory.HSNefAsymp.eventually_le_of_bound <;> assumption)
