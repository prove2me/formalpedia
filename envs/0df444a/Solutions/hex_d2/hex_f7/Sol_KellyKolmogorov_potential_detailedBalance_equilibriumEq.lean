-- Prove2me | solution 1 for KellyKolmogorov.potential_detailedBalance_equilibriumEq
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T07:36:43.834882+00:00
-- url     : https://prove2.me/submissions/dfd36438-6ba8-48cc-a20a-dad550602a3a

import Mathlib
import Definitions.hex_9e.hex_fc.Def_KellyKolmogorov_KolmogorovCycle
import Definitions.hex_f6.hex_a5.Def_KellyKolmogorov_fwdProd
import Definitions.hex_96.hex_d1.Def_KellyKolmogorov_revProd
import Definitions.hex_8f.hex_f6.Def_KellyKolmogorov_IsPathFromTo
import Definitions.hex_b4.hex_a8.Def_KellyKolmogorov_DetailedBalance
import Definitions.hex_3a.hex_74.Def_KellyKolmogorov_EquilibriumEq
import Theorems.hex_51.hex_9b.Thm_KellyKolmogorov_potential_path_independent

open scoped NNReal ENNReal

namespace KellyDBAux

open KellyKolmogorov

variable {𝒮 : Type*}

theorem fwd_cons_cons (w : 𝒮 → 𝒮 → ℝ≥0) (a b : 𝒮) (t : List 𝒮) :
    fwdProd w (a :: b :: t) = w a b * fwdProd w (b :: t) := by
  simp [fwdProd]

theorem rev_cons_cons (w : 𝒮 → 𝒮 → ℝ≥0) (a b : 𝒮) (t : List 𝒮) :
    revProd w (a :: b :: t) = w b a * revProd w (b :: t) := by
  simp [revProd]

/-- One direction of detailed balance, when `w j k > 0`. -/
theorem half (w : 𝒮 → 𝒮 → ℝ≥0) (hw : KolmogorovCycle w) (j₀ : 𝒮) (B : ℝ) (m : 𝒮 → ℝ)
    (hm : ∀ j, ∃ l : List 𝒮, IsPathFromTo l j j₀ ∧ 0 < fwdProd w l ∧
      m j = B * (revProd w l : ℝ) / (fwdProd w l : ℝ))
    (j k : 𝒮) (hjk : 0 < w j k) :
    m j * (w j k : ℝ) = m k * (w k j : ℝ) := by
  obtain ⟨lj, hlj, hfj, hmj⟩ := hm j
  obtain ⟨lk, ⟨hkh, hkl⟩, hfk, hmk⟩ := hm k
  rcases lk with _ | ⟨b, t⟩
  · simp at hkh
  simp only [List.head?_cons, Option.some.injEq] at hkh
  subst hkh
  have hp : IsPathFromTo (j :: b :: t) j j₀ := by
    refine ⟨rfl, ?_⟩
    rw [List.getLast?_cons_cons]; exact hkl
  have hfp : 0 < fwdProd w (j :: b :: t) := by
    rw [fwd_cons_cons]; exact mul_pos hjk hfk
  have hind := potential_path_independent w hw lj (j :: b :: t) j j₀ hlj hp hfj hfp
  rw [fwd_cons_cons, rev_cons_cons] at hind
  have hind' : (revProd w lj : ℝ) / (fwdProd w lj : ℝ) =
      ((w b j : ℝ) * (revProd w (b :: t) : ℝ)) / ((w j b : ℝ) * (fwdProd w (b :: t) : ℝ)) := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hind
    simpa [NNReal.coe_div, NNReal.coe_mul] using this
  have hjk' : (w j b : ℝ) ≠ 0 := by exact_mod_cast hjk.ne'
  have hfk' : (fwdProd w (b :: t) : ℝ) ≠ 0 := by exact_mod_cast hfk.ne'
  rw [hmj, hmk, mul_div_assoc, hind']
  field_simp

theorem detailedBalance (w : 𝒮 → 𝒮 → ℝ≥0) (hw : KolmogorovCycle w) (j₀ : 𝒮) (B : ℝ)
    (m : 𝒮 → ℝ)
    (hm : ∀ j, ∃ l : List 𝒮, IsPathFromTo l j j₀ ∧ 0 < fwdProd w l ∧
      m j = B * (revProd w l : ℝ) / (fwdProd w l : ℝ)) :
    DetailedBalance m w := by
  intro j k
  rcases (eq_zero_or_pos (w j k)).symm with h | h
  · exact half w hw j₀ B m hm j k h
  rcases (eq_zero_or_pos (w k j)).symm with h' | h'
  · exact (half w hw j₀ B m hm k j h').symm
  rw [h, h']
  simp

end KellyDBAux

open KellyDBAux KellyKolmogorov in
theorem solution {𝒮 : Type*} (w : 𝒮 → 𝒮 → ℝ≥0)
    (hw : KolmogorovCycle w) (j₀ : 𝒮) (B : ℝ) (hB : 0 < B) (m : 𝒮 → ℝ)
    (hm : ∀ j, ∃ l : List 𝒮, IsPathFromTo l j j₀ ∧ 0 < fwdProd w l ∧
      m j = B * (revProd w l : ℝ) / (fwdProd w l : ℝ)) :
    DetailedBalance m w ∧ EquilibriumEq m w := by
  have hdb := detailedBalance w hw j₀ B m hm
  have hnn : ∀ j, 0 ≤ m j := by
    intro j
    obtain ⟨l, -, -, hmj⟩ := hm j
    rw [hmj]
    positivity
  refine ⟨hdb, fun j => ?_⟩
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (hnn j), ← ENNReal.ofReal_mul (hnn k), hdb j k]
