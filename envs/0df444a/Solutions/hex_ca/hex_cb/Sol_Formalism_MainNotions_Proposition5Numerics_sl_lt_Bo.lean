-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.sl_lt_Bo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T12:48:40.499692+00:00
-- url     : https://prove2.me/submissions/c12f9912-bd9f-4a98-819f-a041d9ad570c

import Definitions.hex_e8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TriangularCountLeSq
import Definitions.hex_20.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeCubeMul
import Theorems.hex_f0.hex_2c.Thm_P2M_Formalism_MainNotions_Proposition5Numerics_posU_mem__27085e17b3fc
import Theorems.hex_fc.hex_ce.Thm_Formalism_MainNotions_Proposition5Numerics_Bo_ge
import Theorems.hex_38.hex_98.Thm_Formalism_MainNotions_Proposition5Numerics_sl_lt_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (p : ℕ) (hp : 1 ≤ p) (deg : Fin n' → ℕ) (a : ℝ) (ha : 0 < a)
    (hdeg : ∀ s ∈ Fr.TT, a ≤ (deg s : ℝ)) (Y : ℝ) (k : ℕ) (hY : 2 ≤ Y) (hk : 1 ≤ k) {J : ℕ} (nL : ZMod J → ℕ)
    (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (j : ZMod J) (u : ℕ) (hu : u < nL j + r) :
    3 / 8 * slU Fr p deg Y k nL j u < Bo p Fr deg (segZ j) (posU Fr (nL j) (segZ j) u) / 2 := by
  have hu' : u < (Fr.LLset (segZ j)).card + r := by rw [← hnL j]; exact hu
  obtain ⟨hx1, hx2⟩ := posU_mem' hV hr (segZ j) u hu'
  rw [← hnL j] at hx1 hx2
  have hB := Bo_ge hV hr p hp deg a hdeg (segZ j) _ hx1 hx2
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpos : 0 < Bo p Fr deg (segZ j) (posU Fr (nL j) (segZ j) u) := lt_of_lt_of_le (by positivity) hB
  unfold slU
  exact sl_lt_real _ Y (k : ℝ) _ rfl hpos hY (by exact_mod_cast hk)
end Formalism.MainNotions.Proposition5Numerics
