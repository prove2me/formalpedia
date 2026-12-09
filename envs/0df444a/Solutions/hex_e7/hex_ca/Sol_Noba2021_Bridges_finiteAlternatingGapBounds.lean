-- Prove2me | solution 1 for Noba2021.Bridges.finiteAlternatingGapBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:26:11.664101+00:00
-- url     : https://prove2.me/submissions/7d82ec8f-ef5f-41cb-99be-fc5dde97a142

import Theorems.hex_17.hex_97.Thm_Noba2021_Bridges_clippedGapSaturation
import Mathlib
open Set
set_option autoImplicit false

theorem solution (ε : ℝ) (hε : 0 ≤ ε) (u d : ℕ → ℝ)
    (g L R : ℕ → ℝ) (hg₀ : g 0 = 0) (hL₀ : L 0 = 0) (hR₀ : R 0 = 0)
    (hstep : ∀ i,
      let a := max 0 (u i)-max 0 (u i-(ε-g i))
      let b := max 0 (d i)-max 0 (d i-(g i+a))
      g (i+1) = g i+a-b ∧ L (i+1) = L i+a ∧ R (i+1) = R i+b) :
    ∀ i, g i ∈ Icc 0 ε ∧ L i ∈ Icc 0 (i*ε) ∧ R i ∈ Icc 0 (i*ε) := by
  intro i
  induction i with
  | zero => simp [hg₀,hL₀,hR₀,hε]
  | succ i ih =>
    obtain ⟨hg,hL,hR⟩ := ih
    let a := max 0 (u i)-max 0 (u i-(ε-g i))
    let b := max 0 (d i)-max 0 (d i-(g i+a))
    have Ha : a ∈ Icc 0 (ε-g i) :=
      (Noba2021.Bridges.clippedGapSaturation (u i) (ε-g i) (sub_nonneg.mpr hg.2)).1
    have hb : 0 ≤ g i+a := add_nonneg hg.1 Ha.1
    have Hb : b ∈ Icc 0 (g i+a) :=
      (Noba2021.Bridges.clippedGapSaturation (d i) (g i+a) hb).1
    have H := hstep i
    change g (i+1)=g i+a-b ∧ L (i+1)=L i+a ∧ R (i+1)=R i+b at H
    rcases H with ⟨hG,hLL,hRR⟩
    rw [hG,hLL,hRR,Nat.cast_succ,add_mul,one_mul]
    exact ⟨⟨by linarith [Hb.2],by linarith [Ha.2,Hb.1]⟩,
      ⟨add_nonneg hL.1 Ha.1,by linarith [hL.2,Ha.2,hg.1]⟩,
      ⟨add_nonneg hR.1 Hb.1,by linarith [hR.2,Hb.2,Ha.2]⟩⟩
