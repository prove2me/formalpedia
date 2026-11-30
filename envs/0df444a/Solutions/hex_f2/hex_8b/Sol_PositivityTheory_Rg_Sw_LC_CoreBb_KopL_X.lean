-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LC.CoreBb.KopL_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T11:44:16.606077+00:00
-- url     : https://prove2.me/submissions/0caf6c55-3739-4d89-81d2-fe209a94a6e4

import Definitions.hex_0f.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_CoreSt
import Definitions.hex_d9.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_ProdMapPowSingle
import Theorems.hex_54.hex_ff.Thm_PositivityTheory_Rg_Sw_LC_CoreBb_KopL_apply
import Theorems.hex_ba.hex_be.Thm_PositivityTheory_Rg_Sw_LC_CoreBb_collapse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.CoreBb
open PositivityTheory.Rg.Sw
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.LC.CoreBb
theorem _root_.solution (ε : Fin m → Bool) (i j : Fin n) (k : Fin m × Fin n × Bool) :
    KopL ε i j (X k) = if ε k.1 then (if k.2.2 = false ∧ k.2.1 = j then X (k.1, i, false) else 0)
      else (if k.2.2 = true ∧ k.2.1 = i then -X (k.1, j, true) else 0) := by
  classical
  rw [KopL_apply]
  have h1 : ∀ a : Fin m, X (a, i, false) * pderiv (a, j, false) (X k : PX m n) =
      if k = (a, j, false) then X (a, i, false) else 0 := by
    intro a; rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp
  have h2 : ∀ a : Fin m, X (a, j, true) * pderiv (a, i, true) (X k : PX m n) =
      if k = (a, i, true) then X (a, j, true) else 0 := by
    intro a; rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp
  simp only [h1, h2]
  rw [collapse (fun a => ε a = true) j false (fun a => X (a, i, false)) k,
    collapse (fun a => ε a = false) i true (fun a => X (a, j, true)) k]
  obtain ⟨a, c, b⟩ := k
  cases hε : ε a <;> cases b <;> by_cases hcj : c = j <;> by_cases hci : c = i <;> simp [hε, hcj, hci] <;>
    split_ifs <;> simp
end PositivityTheory.Rg.Sw.LC.CoreBb
