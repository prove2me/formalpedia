-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NatCoh.E_ch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:14:08.975409+00:00
-- url     : https://prove2.me/submissions/29e1c385-dc62-47c9-85e0-8d5036a80de6

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_71.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainDegreeZeroSubsingleton
import Theorems.hex_c6.hex_e2.Thm_GlobalTheory_CompanionTheory_NatCoh_val_ch
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_CompanionTheory_NatCoh_chain_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' v u v' u' v'' u''
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NatCoh
namespace GlobalTheory.CompanionTheory.NatCoh
theorem _root_.solution {n : ℕ} (b : ℕ) (c : Fin (n + 1) → ℕ) (hc : Monotone c) :
    E b (ch c hc) = ch (sn c (c (Fin.last n) + b)) (sn_mono hc (Nat.le_add_right _ _)) := by
  refine chain_ext fun i j φ => ?_
  have hij := leOfHom φ
  have key : ∀ x, ht (ch c hc) x = c x - c 0 := fun x => rfl
  have h0 : ∀ x, c 0 ≤ c x := fun x => hc (Fin.zero_le x)
  unfold E
  rw [val_ch, val_ch]
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [sn_castSucc, sn_last, key]
      have := h0 i
      have := h0 (Fin.last n)
      have := hc (Fin.le_last i)
      omega
  | cast j =>
    induction i using Fin.lastCases with
    | last =>
      exfalso
      have : (Fin.last _ : Fin (n + 2)).1 ≤ j.castSucc.1 := hij
      simp at this
      have := j.2
      omega
    | cast i =>
      simp only [sn_castSucc, key]
      have := h0 i
      have := h0 j
      have := hc (show i ≤ j by simpa using hij)
      omega
end GlobalTheory.CompanionTheory.NatCoh
