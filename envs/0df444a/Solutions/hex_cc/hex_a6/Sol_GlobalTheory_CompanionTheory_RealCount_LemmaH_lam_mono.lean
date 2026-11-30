-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.LemmaH.lam_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:07:41.107082+00:00
-- url     : https://prove2.me/submissions/95b738e4-ffe4-47d5-aaf1-e3b28fd17446

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Theorems.hex_2f.hex_2f.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_lam_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCount.LemmaH
theorem _root_.solution (lam : Fin n → ℤ) (hl : StrictAnti lam) {a b : Fin n} (hab : a ≤ b) :
    lam b + ((b : ℕ) : ℤ) ≤ lam a + ((a : ℕ) : ℤ) := by
  obtain ⟨d, hd⟩ : ∃ d, (b : ℕ) = a + d := ⟨b - a, by have := Fin.le_def.1 hab; omega⟩
  have h := lam_add lam hl d a (by have := b.2; omega)
  have hb : (⟨(a : ℕ) + d, by have := b.2; omega⟩ : Fin n) = b := Fin.ext hd.symm
  rw [hb] at h
  have ha : (⟨(a : ℕ), a.2⟩ : Fin n) = a := rfl
  rw [ha] at h
  rw [hd]
  push_cast
  omega
end GlobalTheory.CompanionTheory.RealCount.LemmaH
