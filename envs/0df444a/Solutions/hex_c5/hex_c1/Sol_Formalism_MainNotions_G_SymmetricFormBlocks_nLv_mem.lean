-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.nLv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:35:28.882692+00:00
-- url     : https://prove2.me/submissions/28020ae9-a947-4c20-9e22-4921059f5fd8

import Definitions.hex_fc.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodCountMem
import Definitions.hex_e3.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegFactNeZero
import Theorems.hex_c5.hex_1f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_degFact_ne_zero
import Theorems.hex_f4.hex_2e.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_goodCount_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM Formalism.GM.M Formalism.GM.ProjS
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : ℤ) (l : (Fin G.T.t → ℕ) × ℕ) :
    ∃ x y : Fin (nLv p (r := r) G D l) → MvPolynomial (M.BVar N r G.T.t) ℚ_[p],
      (∀ i, x i ∈ Ljj p (r := r) G l.1 l.2) ∧ (∀ i, y i ∈ Ljj p (r := r) G l.1 l.2) ∧
      ∀ i j, fockK (G.phiAll p (r := r) l.1 l.2 (x i)) (y j) =
        (if i = j then (p : ℚ_[p]) ^ D else 0) * (degFact G l.1 l.2 : ℚ_[p]) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := goodCount_mem p (bejj p (r := r) G l.1 l.2) (Ljj p (r := r) G l.1 l.2) D
  refine ⟨x, y, hx, hy, fun i j => ?_⟩
  have hd : (degFact G l.1 l.2 : ℚ_[p]) ≠ 0 := by exact_mod_cast degFact_ne_zero G _ _
  have h := hxy i j
  unfold bejj at h
  rw [div_eq_iff hd] at h
  exact h
end Formalism.MainNotions.G.SymmetricFormBlocks
