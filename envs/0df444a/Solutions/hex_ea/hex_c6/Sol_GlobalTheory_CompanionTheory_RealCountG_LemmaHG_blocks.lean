-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.LemmaHG.blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:19:17.698249+00:00
-- url     : https://prove2.me/submissions/1892feea-e181-4b1a-b27c-69d545dd1580

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
import Theorems.hex_6d.hex_ce.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_cut
import Theorems.hex_52.hex_db.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_T_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.LemmaHG
open GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCountG.LemmaHG
theorem _root_.solution (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i < n → f i < n)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (H : ∀ i, i + 1 < n → f i < f (i + 1) ∨ f (i + 1) + 1 = f i) (b : ℕ) (hb : b < n) :
    ∃ p q, p ≤ b ∧ b < q ∧ q ≤ n ∧ (∀ c, c < n → (c < p ↔ f c + c < f b + b)) ∧
      (∀ c, c < n → (c < q ↔ f c + c ≤ f b + b)) ∧ f b + b + 1 = p + q := by
  classical
  have hm := T_mono n f H
  have hex1 : ∃ c, f b + b ≤ f c + c := ⟨b, le_rfl⟩
  have hex2 : ∃ c, c = n ∨ f b + b < f c + c := ⟨n, Or.inl rfl⟩
  obtain ⟨p, hp1, hp2, hpb⟩ : ∃ p, f b + b ≤ f p + p ∧ (∀ c, c < p → f c + c < f b + b) ∧ p ≤ b :=
    ⟨Nat.find hex1, Nat.find_spec hex1, fun c hc => not_le.1 (Nat.find_min hex1 hc),
      Nat.find_min' hex1 le_rfl⟩
  obtain ⟨q, hq1, hq2, hqn⟩ : ∃ q, (q = n ∨ f b + b < f q + q) ∧
      (∀ c, c < q → c ≠ n ∧ f c + c ≤ f b + b) ∧ q ≤ n :=
    ⟨Nat.find hex2, Nat.find_spec hex2, fun c hc => by
      have := Nat.find_min hex2 hc
      push_neg at this
      exact this, Nat.find_min' hex2 (Or.inl rfl)⟩
  have hbq : b < q := by
    by_contra hcon
    rcases hq1 with h | h
    · omega
    · have := hm q b (by omega) hb
      omega
  have chp : ∀ c, c < n → (c < p ↔ f c + c < f b + b) := by
    intro c hc
    refine ⟨hp2 c, fun h => ?_⟩
    by_contra hcon
    have := hm p c (by omega) hc
    omega
  have chq : ∀ c, c < n → (c < q ↔ f c + c ≤ f b + b) := by
    intro c hc
    refine ⟨fun h => (hq2 c h).2, fun h => ?_⟩
    by_contra hcon
    rcases hq1 with h1 | h1
    · omega
    · have := hm q c (by omega) hc
      omega
  refine ⟨p, q, hpb, hbq, hqn, chp, chq, ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hTp : f p + p = f b + b := le_antisymm ((chq p (by omega)).1 (by omega)) hp1
  have hTq : f r + r = f b + b :=
    le_antisymm ((chq _ (by omega)).1 (by omega)) (hm b r (by omega) (by omega))
  have hup : f p < r + 1 := by
    by_cases hqn' : r + 1 < n
    · have h1 : f b + b < f (r + 1) + (r + 1) := by
        rcases hq1 with h1 | h1
        · omega
        · exact h1
      have hasc : f r < f (r + 1) := by
        rcases H r hqn' with h | h <;> omega
      exact (cut n f hf hinj H r hqn' hasc).1 p (by omega)
    · have : r + 1 = n := by omega
      rw [this]
      exact hf p (by omega)
  have hlo : p ≤ f r := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · omega
    · obtain ⟨s, rfl⟩ : ∃ s, p = s + 1 := ⟨p - 1, by omega⟩
      have h1 := hp2 s (by omega)
      have hsn : s + 1 < n := by omega
      have hasc : f s < f (s + 1) := by
        rcases H s hsn with h | h <;> omega
      exact (cut n f hf hinj H s hsn hasc).2 r (by omega) (by omega)
  omega
end GlobalTheory.CompanionTheory.RealCountG.LemmaHG
