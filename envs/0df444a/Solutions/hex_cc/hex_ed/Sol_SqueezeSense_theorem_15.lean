-- Prove2me | solution 1 for SqueezeSense.theorem_15
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T20:09:31.758555+00:00
-- url     : https://prove2.me/submissions/bd127256-1128-4636-8f66-851fba49e76e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols
import Theorems.hex_8d.hex_06.Thm_SqueezeSense_theorem_39
import Theorems.hex_3d.hex_80.Thm_SqueezeSense_theorem_50
import Theorems.hex_23.hex_cf.Thm_SqueezeSense_theorem_51

open MeasureTheory ProbabilityTheory Filter Topology
open SqueezeSense

namespace Thm15

/-- For `T ≥ 1` there is a tie-breaking rule picking a non-zero maximiser of any score function on
the non-zero bit strings. -/
lemma exists_maxPick (T : ℕ) (hT : 1 ≤ T) :
    ∃ pick : ((Fin T → Bool) → ℕ) → (Fin T → Bool), IsMaxPick pick := by
  have hex : ∀ Y : (Fin T → Bool) → ℕ,
      ∃ r : Fin T → Bool, r ≠ zeroStr T ∧ ∀ r' : Fin T → Bool, r' ≠ zeroStr T → Y r' ≤ Y r := by
    intro Y
    have hne : (Finset.univ.filter (fun r : Fin T → Bool => r ≠ zeroStr T)).Nonempty := by
      refine ⟨fun _ => true, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h
      have h2 := congrFun h ⟨0, hT⟩
      simp [zeroStr] at h2
    obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun r : Fin T → Bool => r ≠ zeroStr T) Y hne
    exact ⟨r, (Finset.mem_filter.mp hr).2,
      fun r' hr' => hmax r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩)⟩
  exact ⟨fun Y => (hex Y).choose, fun Y => (hex Y).choose_spec⟩

lemma nTableI_eq (T : ℕ) (z : ℝ) :
    nTableI T z = ⌈8 * Real.log (3 * 2 ^ T) * Real.exp (4 * Real.exp (-z ^ 2 / 4) * T)⌉₊ := by
  rw [nTableI]
  congr 1
  ring

/-- **Theorem 15** by reduction: F3 from `theorem_39`, F4 from `theorem_50`, the polynomial-time
part from `theorem_51`. -/
theorem thm15 :
    (∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 1 ≤ z → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
      (∀ (S : ℝ) (G : GTree (Fin T → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
        Solves14 T (pulsedSig φ) G → (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) ∧
      ∃ G : GTree (Fin T → Bool),
        IsGaussProtocol z ((T : ℝ) * ⌈8 * Real.log (3 * 2 ^ T) * Real.exp (4 * Real.exp (-z ^ 2 / 4) * T)⌉₊)
          (pulsedSig φ) G ∧ Solves14 T (pulsedSig φ) G) ∧
    ∃ (k : ℕ) (C : ℝ) (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool),
      ∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 2 * Real.sqrt (2 * Real.log (10 * T)) ≤ z →
        ∀ (φ : ℝ → ℝ), IsPulseShape φ →
          ∃ (exps : List GaussExp) (test : BitTest) (dec : List Bool → Fin T → Bool) (adv : List Bool),
            IsGaussProtocol z (exps.map GaussExp.dur).sum (pulsedSig φ) (readoutTree test exps dec) ∧
              Solves14 T (pulsedSig φ) (readoutTree test exps dec) ∧
              CompTimeLe (ι := Unit) (exps.map GaussExp.dur).sum exps.length (fun _ bs => adv ++ bs)
                (fun _ bs => List.ofFn (dec bs)) tm ein eout (C * (T : ℝ) ^ k) := by
  refine ⟨?_, ?_⟩
  · intro T hT z hz φ hφ
    refine ⟨?_, ?_⟩
    · intro S G hG hSol
      exact (SqueezeSense.theorem_39 T hT z hz φ hφ).1 S G hG hSol
    · obtain ⟨pick, hpick⟩ := exists_maxPick T hT
      obtain ⟨hG, hSol⟩ := SqueezeSense.theorem_50 T hT z hz φ hφ pick hpick
      refine ⟨SqueezeSense.tableI T z pick, ?_, hSol⟩
      rw [← nTableI_eq T z]
      exact hG
  · obtain ⟨k, C, tm, ein, eout, h51⟩ := SqueezeSense.theorem_51
    refine ⟨k, C, tm, ein, eout, ?_⟩
    intro T hT z hz φ hφ
    obtain ⟨hG, hSol, adv, hCT⟩ := h51 T hT z hz φ hφ
    have hsum : ((List.replicate (25 * T * T) (SqueezeSense.unitReadoutExp z)).map GaussExp.dur).sum
        = 25 * (T : ℝ) ^ 2 := by
      rw [List.map_replicate, List.sum_replicate]
      simp only [SqueezeSense.unitReadoutExp, nsmul_eq_mul]
      push_cast
      ring
    have hlen : (List.replicate (25 * T * T) (SqueezeSense.unitReadoutExp z)).length = 25 * T * T := by
      simp
    exact ⟨List.replicate (25 * T * T) (SqueezeSense.unitReadoutExp z), BitTest.half 1 0 (1/2),
      SqueezeSense.decTableII T (25 * T), adv, by rw [hsum]; exact hG, hSol, by rw [hsum, hlen]; exact hCT⟩

end Thm15

theorem solution :
    (∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 1 ≤ z → ∀ (φ : ℝ → ℝ), IsPulseShape φ →
      (∀ (S : ℝ) (G : GTree (Fin T → Bool)), IsGaussProtocol z S (pulsedSig φ) G →
        Solves14 T (pulsedSig φ) G → (T : ℝ) * ((1 / 3) * Real.exp (Real.exp (-3 * z ^ 2) * T / 90) - 1) ≤ S) ∧
      ∃ G : GTree (Fin T → Bool),
        IsGaussProtocol z ((T : ℝ) *
            ⌈8 * Real.log (3 * 2 ^ T) * Real.exp (4 * Real.exp (-z ^ 2 / 4) * T)⌉₊)
          (pulsedSig φ) G ∧ Solves14 T (pulsedSig φ) G) ∧
    ∃ (k : ℕ) (C : ℝ) (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool),
      ∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 2 * Real.sqrt (2 * Real.log (10 * T)) ≤ z →
        ∀ (φ : ℝ → ℝ), IsPulseShape φ →
          ∃ (exps : List GaussExp) (test : BitTest) (dec : List Bool → Fin T → Bool)
            (adv : List Bool),
            IsGaussProtocol z (exps.map GaussExp.dur).sum (pulsedSig φ) (readoutTree test exps dec) ∧
              Solves14 T (pulsedSig φ) (readoutTree test exps dec) ∧
              CompTimeLe (ι := Unit) (exps.map GaussExp.dur).sum exps.length (fun _ bs => adv ++ bs)
                (fun _ bs => List.ofFn (dec bs)) tm ein eout (C * (T : ℝ) ^ k) := Thm15.thm15
