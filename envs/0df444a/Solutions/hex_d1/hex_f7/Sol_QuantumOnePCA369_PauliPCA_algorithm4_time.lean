-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.algorithm4_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:15:56.038178+00:00
-- url     : https://prove2.me/submissions/160e478e-d15f-43e2-a4b5-a78ffd2f458a

import Mathlib
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
theorem cost_bind {α β : Type} (x : Timed α) (f : α → Timed β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
theorem val_bind {α β : Type} (x : Timed α) (f : α → Timed β) :
    (x >>= f).val = (f x.val).val := rfl
theorem cost_pure {α : Type} (a : α) : (pure a : Timed α).cost = 0 := rfl
theorem cost_op {α : Type} (a : α) : (op a).cost = 1 := rfl
theorem val_op {α : Type} (a : α) : (op a).val = a := rfl
theorem cost_tab {ι α : Type} [Fintype ι] (f : ι → Timed α) :
    (tab f).cost = ∑ i, ((f i).cost + 1) := rfl
theorem cost_sumC {ι β : Type} [Fintype ι] [AddCommMonoid β] (f : ι → Timed β) :
    (sumC f).cost = ∑ i, ((f i).cost + 1) := rfl
theorem cost_allC {ι : Type} [Fintype ι] (f : ι → Timed Bool) :
    (allC f).cost = ∑ i, ((f i).cost + 1) := rfl
theorem cost_ite {α : Type} (c : Prop) [Decidable c] (A B : Timed α) :
    (if c then A else B).cost = if c then A.cost else B.cost := by split <;> rfl
theorem cost_dite {α : Type} (c : Prop) [Decidable c] (A : c → Timed α) (B : ¬ c → Timed α) :
    (if h : c then A h else B h).cost = if h : c then (A h).cost else (B h).cost := by split <;> rfl
theorem cost_foldC {α β : Type} (f : β → α → Timed β) (c : ℕ) (hf : ∀ b a, (f b a).cost = c) :
    ∀ (l : List α) (b : β), (foldC f l b).cost = l.length * (c + 1)
  | [], b => by simp [foldC, cost_pure]
  | a :: as, b => by
    simp only [foldC, cost_bind, hf, cost_op, cost_foldC f c hf as, List.length_cons]
    ring
theorem cost_fwhtC {κ : Type} [Fintype κ] (c : ℂ) :
    ∀ (m : ℕ) (f : Bits m → κ → ℂ), (fwhtC c m f).cost = m * 2 ^ m * (2 * Fintype.card κ + 1)
  | 0, f => by simp [fwhtC, cost_pure]
  | m + 1, f => by
    simp only [fwhtC, cost_bind, cost_tab, cost_op, cost_fwhtC c m]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi, Fintype.card_fin,
      ZMod.card, Finset.prod_const]
    ring
theorem cost_eighC (ch : SpectralChooser) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (eighC ch A).cost = d ^ 3 + 1 := rfl
theorem cost_funCalcC (ch : SpectralChooser) {d : ℕ} (g : ℝ → ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (funCalcC ch g A).cost = d ^ 3 + 1 + (d * 2 + (d * (d * 2 + 1) + (d * (d * 2 + 1) +
      d * (d * (d * 2 + 1) + 1)))) := by
  simp only [funCalcC, matMulC, conjTransposeC, cost_bind, cost_eighC]
  delta Matrix
  simp only [cost_bind, cost_tab, cost_op, cost_sumC]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
theorem cost_opNormC (ch : SpectralChooser) {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (opNormC ch A).cost = d ^ 3 + 1 + d * 2 := by
  simp only [opNormC, cost_bind, cost_eighC]
  rw [cost_foldC _ 1 (fun _ _ => rfl)]
  simp
theorem cost_findFirstC {N : ℕ} (ok : Fin (N + 1) → Bool) :
    (findFirstC ok).cost = (N + 1) * 2 + 1 := by
  simp only [findFirstC, cost_bind, cost_op]
  rw [cost_foldC _ 1 (fun _ _ => rfl)]
  simp
theorem cost_matSubC {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    (matSubC A B).cost = Fintype.card ι * (Fintype.card κ * 2 + 1) := by
  simp only [matSubC]; delta Matrix
  simp [cost_tab, cost_op, Finset.sum_const, Finset.card_univ]
theorem cost_matAddC {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    (matAddC A B).cost = Fintype.card ι * (Fintype.card κ * 2 + 1) := by
  simp only [matAddC]; delta Matrix
  simp [cost_tab, cost_op, Finset.sum_const, Finset.card_univ]
theorem cost_smulMatC {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℂ) (A : Matrix ι κ ℂ) :
    (smulMatC c A).cost = Fintype.card ι * (Fintype.card κ * 2 + 1) := by
  simp only [smulMatC]; delta Matrix
  simp [cost_tab, cost_op, Finset.sum_const, Finset.card_univ]
theorem cost_conjTransposeC {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    (conjTransposeC A).cost = Fintype.card κ * (Fintype.card ι * 2 + 1) := by
  simp only [conjTransposeC]; delta Matrix
  simp [cost_tab, cost_op, Finset.sum_const, Finset.card_univ]
theorem cost_matMulC {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix ι κ ℂ)
    (B : Matrix κ μ ℂ) :
    (matMulC A B).cost = Fintype.card ι * (Fintype.card μ * (Fintype.card κ * 2 + 1) + 1) := by
  simp only [matMulC]; delta Matrix
  simp [cost_tab, cost_op, cost_sumC, Finset.sum_const, Finset.card_univ]
theorem cost_mulVecC {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    (mulVecC A v).cost = Fintype.card ι * (Fintype.card κ * 2 + 1) := by
  simp only [mulVecC]
  simp [cost_tab, cost_op, cost_sumC, Finset.sum_const, Finset.card_univ]
theorem sum_ite_le (N B : ℕ) (P : Fin N → Fin N → Prop) [∀ a b, Decidable (P a b)] :
    ∑ x, (∑ y, ((if P x y then B else 0) + 1) + 1) ≤ N * (N * (B + 1) + 1) := by
  calc ∑ x, (∑ y, ((if P x y then B else 0) + 1) + 1) ≤ ∑ _x : Fin N, (∑ _y : Fin N, (B + 1) + 1) := by
        gcongr with x _ y _
        split_ifs <;> omega
    _ = N * (N * (B + 1) + 1) := by simp
theorem cost_lepskii_le (ch : SpectralChooser) (d M : ℕ) (βmin2 βmax2 δ : ℝ)
    (X : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    (lepskii ch d M βmin2 βmax2 δ X).cost ≤
      20 * (lepskiiI βmin2 βmax2 + 1) ^ 2 * (M + 1) * (d + 1) ^ 3 := by
  simp only [lepskii, cost_bind, cost_op, cost_pure]
  simp only [cost_bind, cost_tab, cost_op, cost_sumC, cost_allC, cost_ite, cost_funCalcC, cost_findFirstC,
    cost_matSubC, cost_smulMatC, cost_opNormC, cost_pure]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
  have h := sum_ite_le ((op (lepskiiI βmin2 βmax2)).val + 1) (d * (d * 2 + 1) + (d ^ 3 + 1 + d * 2 + (1 + 1)))
    (fun x y => x < y)
  simp only [val_op] at h ⊢
  generalize lepskiiI βmin2 βmax2 = I at h ⊢
  have key : 1 + (1 + ((I + 1) * (1 + (1 + (M * (1 + (d ^ 3 + 1 + (d * 2 + (d * (d * 2 + 1) + (d * (d * 2 + 1) + d * (d * (d * 2 + 1) + 1))))) + 1) + (d * (d * (M * (1 + 1) + 1) + 1) + d * (d * 2 + 1)))) + 1) + ((I + 1) * ((I + 1) * (d * (d * 2 + 1) + (d ^ 3 + 1 + d * 2 + (1 + 1)) + 1) + 1) + ((I + 1) * 2 + 1 + 0)))) ≤ 20 * (I + 1) ^ 2 * (M + 1) * (d + 1) ^ 3 :=
    Nat.le.intro (k := 20*I^2*M*d^3 + 60*I^2*M*d^2 + 60*I^2*M*d + 20*I^2*M + 19*I^2*d^3 + 58*I^2*d^2 + 57*I^2*d + 16*I^2 + 37*I*M*d^3 + 113*I*M*d^2 + 115*I*M*d + 37*I*M + 38*I*d^3 + 113*I*d^2 + 112*I*d + 26*I + 17*M*d^3 + 53*M*d^2 + 55*M*d + 17*M + 19*d^3 + 55*d^2 + 55*d + 7) (by ring)
  linarith
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
theorem cost_alg2Round_le (ℓ m k₀ : ℕ) (A : Matrix (Fin m) (Fin m) (ZMod 2)) (c : Bits m)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) :
    (alg2Round ℓ m k₀ A c U).cost + 1 ≤ 40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2 := by
  simp only [alg2Round, cost_bind, cost_tab, cost_op, cost_sumC, cost_fwhtC]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi, Fintype.card_fin,
      ZMod.card, Finset.prod_const, Fintype.card_prod]
  obtain ⟨x, hx⟩ : ∃ x, 2 ^ m = x + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
  obtain ⟨y, hy⟩ : ∃ y, 2 ^ ℓ = y + 1 := ⟨2 ^ ℓ - 1, by have := Nat.one_le_two_pow (n := ℓ); omega⟩
  rw [hx, hy]
  exact Nat.le.intro (k := 40*k₀^2*m^2*x*y + 40*k₀^2*m^2*x + 40*k₀^2*m^2*y + 40*k₀^2*m^2 + 78*k₀^2*m*x*y + 78*k₀^2*m*x + 78*k₀^2*m*y + 78*k₀^2*m + 36*k₀^2*x*y + 36*k₀^2*x + 36*k₀^2*y + 36*k₀^2 + 80*k₀*m^2*x*y + 80*k₀*m^2*x + 80*k₀*m^2*y + 80*k₀*m^2 + 156*k₀*m*x*y + 156*k₀*m*x + 156*k₀*m*y + 156*k₀*m + 75*k₀*x*y + 75*k₀*x + 75*k₀*y + 75*k₀ + 40*m^2*x*y + 36*m^2*x + 40*m^2*y + 36*m^2 + 77*m*x*y + 71*m*x + 77*m*y + 71*m + 36*x*y + 31*x + 35*y + 29) (by ring)
theorem cost_alg2_le' (ℓ m k₀ R : ℕ) (A : Fin R → SymF2 m) (c : Fin R → Bits m)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) :
    (alg2 ℓ m k₀ R A c U).cost ≤ R * (40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2) := by
  have hcost : (alg2 ℓ m k₀ R A c U).cost =
      ∑ r : Fin R, ((alg2Round ℓ m k₀ (A r).1 (c r) U).cost + 1) := rfl
  rw [hcost]
  calc ∑ r : Fin R, ((alg2Round ℓ m k₀ (A r).1 (c r) U).cost + 1)
      ≤ ∑ _r : Fin R, 40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2 :=
        Finset.sum_le_sum (fun r _ => cost_alg2Round_le ℓ m k₀ (A r).1 (c r) U)
    _ = _ := by simp
theorem cost_alg2_le (n ℓ m k k₀ R : ℕ) (A : Fin R → SymF2 m) (c : Fin R → Bits m)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (hn : ℓ + m = n) (hk : 1 ≤ k) (hk0 : k₀ ≤ 2 * k) :
    (alg2 ℓ m k₀ R A c U).cost ≤ 360 * 2 ^ n * (n + 1) ^ 2 * k ^ 2 * R := by
  have hcost : (alg2 ℓ m k₀ R A c U).cost =
      ∑ r : Fin R, ((alg2Round ℓ m k₀ (A r).1 (c r) U).cost + 1) := rfl
  have h1 : (alg2 ℓ m k₀ R A c U).cost ≤ R * (40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2) := by
    rw [hcost]
    calc ∑ r : Fin R, ((alg2Round ℓ m k₀ (A r).1 (c r) U).cost + 1)
        ≤ ∑ _r : Fin R, 40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2 :=
          Finset.sum_le_sum (fun r _ => cost_alg2Round_le ℓ m k₀ (A r).1 (c r) U)
      _ = _ := by simp
  have h2 : 2 ^ ℓ * 2 ^ m = 2 ^ n := by rw [← pow_add, hn]
  have h3 : (m + 1) ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : (k₀ + 1) ^ 2 ≤ 9 * k ^ 2 := by
    have : k₀ + 1 ≤ 3 * k := by omega
    calc (k₀ + 1) ^ 2 ≤ (3 * k) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 9 * k ^ 2 := by ring
  calc (alg2 ℓ m k₀ R A c U).cost ≤ R * (40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2) := h1
    _ = R * (40 * (2 ^ ℓ * 2 ^ m) * (m + 1) ^ 2 * (k₀ + 1) ^ 2) := by ring
    _ ≤ R * (40 * 2 ^ n * (n + 1) ^ 2 * (9 * k ^ 2)) := by rw [h2]; gcongr
    _ = 360 * 2 ^ n * (n + 1) ^ 2 * k ^ 2 * R := by ring
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
theorem cost_alg3Rounds_le (n ℓ m k₀ R : ℕ) (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (rnd : Fin R → SymF2 m × Bits m) (out : Fin R → Bits m → Bits ℓ → Bits n) :
    (alg3Rounds n ℓ m k₀ R U rnd out).cost ≤
      R * (80 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) := by
  simp only [alg3Rounds, cost_bind, cost_tab, cost_op, cost_sumC]
  conv_lhs => arg 2; arg 2; ext i; arg 1; arg 2; arg 2; arg 2; rw [cost_foldC _
    (ℓ * 2 + (m * 2 + (1 + (k₀ * (k₀ * 2 + 1) + (k₀ * (k₀ * 2 + 1) + 1))))) (fun _ _ => by
    simp [cost_bind, cost_tab, cost_op, cost_sumC, cost_smulMatC, cost_matAddC])]
  simp only [Finset.length_toList, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi,
    Fintype.card_fin, ZMod.card, Finset.prod_const, Fintype.card_prod]
  have h2 := cost_alg2_le' ℓ m k₀ R (fun r => (rnd r).1) (fun r => (rnd r).2) U
  have h3 : R * (2 ^ m * (m * (m * (1 + 1) + 1 + 1) + 1) + (1 + (2 ^ ℓ * (k₀ * (k₀ * (1 + 1) + 1) + 1) +
      2 ^ m * 2 ^ ℓ * (ℓ * 2 + (m * 2 + (1 + (k₀ * (k₀ * 2 + 1) + (k₀ * (k₀ * 2 + 1) + 1)))) + 1))) + 1)
      ≤ R * (40 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) := by
    apply Nat.mul_le_mul_left
    obtain ⟨x, hx⟩ : ∃ x, 2 ^ m = x + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
    obtain ⟨y, hy⟩ : ∃ y, 2 ^ ℓ = y + 1 := ⟨2 ^ ℓ - 1, by have := Nat.one_le_two_pow (n := ℓ); omega⟩
    rw [hx, hy]
    exact Nat.le.intro (k := 40*k₀^2*ℓ^2*x*y + 40*k₀^2*ℓ^2*x + 40*k₀^2*ℓ^2*y + 40*k₀^2*ℓ^2 + 80*k₀^2*ℓ*m*x*y + 80*k₀^2*ℓ*m*x + 80*k₀^2*ℓ*m*y + 80*k₀^2*ℓ*m + 80*k₀^2*ℓ*x*y + 80*k₀^2*ℓ*x + 80*k₀^2*ℓ*y + 80*k₀^2*ℓ + 40*k₀^2*m^2*x*y + 40*k₀^2*m^2*x + 40*k₀^2*m^2*y + 40*k₀^2*m^2 + 80*k₀^2*m*x*y + 80*k₀^2*m*x + 80*k₀^2*m*y + 80*k₀^2*m + 36*k₀^2*x*y + 36*k₀^2*x + 34*k₀^2*y + 34*k₀^2 + 80*k₀*ℓ^2*x*y + 80*k₀*ℓ^2*x + 80*k₀*ℓ^2*y + 80*k₀*ℓ^2 + 160*k₀*ℓ*m*x*y + 160*k₀*ℓ*m*x + 160*k₀*ℓ*m*y + 160*k₀*ℓ*m + 160*k₀*ℓ*x*y + 160*k₀*ℓ*x + 160*k₀*ℓ*y + 160*k₀*ℓ + 80*k₀*m^2*x*y + 80*k₀*m^2*x + 80*k₀*m^2*y + 80*k₀*m^2 + 160*k₀*m*x*y + 160*k₀*m*x + 160*k₀*m*y + 160*k₀*m + 78*k₀*x*y + 78*k₀*x + 77*k₀*y + 77*k₀ + 40*ℓ^2*x*y + 40*ℓ^2*x + 40*ℓ^2*y + 40*ℓ^2 + 80*ℓ*m*x*y + 80*ℓ*m*x + 80*ℓ*m*y + 80*ℓ*m + 78*ℓ*x*y + 78*ℓ*x + 78*ℓ*y + 78*ℓ + 40*m^2*x*y + 38*m^2*x + 40*m^2*y + 38*m^2 + 78*m*x*y + 76*m*x + 78*m*y + 76*m + 37*x*y + 36*x + 36*y + 33) (by ring)
  have h4 : (m + 1) ^ 2 ≤ (ℓ + m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h5 : R * (40 * 2 ^ ℓ * 2 ^ m * (m + 1) ^ 2 * (k₀ + 1) ^ 2) ≤
      R * (40 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) := by gcongr
  calc _ ≤ R * (40 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) +
        R * (40 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) := add_le_add (h2.trans h5) h3
    _ = _ := by ring
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
theorem sum_lepskii_le (ch : SpectralChooser) (ℓ k₀ M : ℕ) (a b c : ℝ)
    (f : Bits ℓ → ℕ → Matrix (Fin k₀) (Fin k₀) ℂ) :
    ∑ s : Bits ℓ, ((lepskii ch k₀ M a b c (f s)).cost + 1) ≤
      2 ^ ℓ * (20 * (lepskiiI a b + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1) := by
  calc _ ≤ ∑ _s : Bits ℓ, (20 * (lepskiiI a b + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1) :=
        Finset.sum_le_sum (fun s _ => by
          have := cost_lepskii_le ch k₀ M a b c (f s)
          omega)
    _ = _ := by simp
theorem cost_alg3Decode_le (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ) (R : ℕ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (rnd : Fin R → SymF2 m × Bits m)
    (out : Fin R → Bits m → Bits ℓ → Bits n) :
    (alg3Decode ch n ℓ m k₀ k M p δ R U rnd out).cost ≤
      4 + R * (80 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (k₀ + 1) ^ 2) +
        2 ^ ℓ * (20 * (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1) := by
  simp only [alg3Decode, cost_bind, cost_op, cost_tab]
  have h1 := cost_alg3Rounds_le n ℓ m k₀ R U rnd out
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add h1 (sum_lepskii_le _ _ _ _ _ _ _ _)) 1) 1) 1) 1).trans ?_
  simp only [val_op]
  omega
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem runTime_alg3_le (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (hn : ℓ + m = n)
    (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
    (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) :
    (alg3Protocol ch n ℓ m k₀ k M p δ U).runTime rnd out ≤
      200 * 2 ^ n * (n + 1) ^ 2 * (M + 1) *
        (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) + 1) ^ 2 * (k₀ + 1) ^ 3 := by
  have hR : alg3R ℓ k M p = 2 * M * lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) := rfl
  have hrt : (alg3Protocol ch n ℓ m k₀ k M p δ U).runTime rnd out =
      n * (alg3R ℓ k M p * (2 ^ m * 2 ^ ℓ)) + (alg3Decode ch n ℓ m k₀ k M p δ (alg3R ℓ k M p) U rnd
        (fun r x j => out (r, x, j))).cost := by
    have hc : Fintype.card (alg3Protocol ch n ℓ m k₀ k M p δ U).Copy = alg3R ℓ k M p * (2 ^ m * 2 ^ ℓ) := by
      rw [Fintype.card_congr' (α := (alg3Protocol ch n ℓ m k₀ k M p δ U).Copy) (β := Fin (alg3R ℓ k M p) × Bits m × Bits ℓ) rfl]
      simp [Fintype.card_prod]
    show n * Fintype.card _ + _ = _
    rw [hc]
    rfl
  rw [hrt]
  have hd := cost_alg3Decode_le ch n ℓ m k₀ k M p δ (alg3R ℓ k M p) U rnd (fun r x j => out (r, x, j))
  generalize (alg3Decode ch n ℓ m k₀ k M p δ (alg3R ℓ k M p) U rnd
    (fun r x j => out (r, x, j))).cost = D at hd ⊢
  rw [hR] at hd ⊢
  generalize lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) = I at hd ⊢
  have h2 : 2 ^ m * 2 ^ ℓ = 2 ^ n := by rw [← pow_add]; congr 1; omega
  have h3 : 2 ^ ℓ * 2 ^ m = 2 ^ n := by rw [← pow_add]; congr 1
  have hl : 2 ^ ℓ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlm : ℓ + m + 1 = n + 1 := by omega
  rw [mul_assoc 80 (2 ^ ℓ) (2 ^ m), h3, hlm] at hd
  rw [h2]
  have hl2 : 2 ^ ℓ * (20 * (I + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1) ≤
      2 ^ n * (20 * (I + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1) := Nat.mul_le_mul_right _ hl
  obtain ⟨x, hx⟩ : ∃ x, 2 ^ n = x + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
  rw [hx] at hl2 hd ⊢
  have key : n * (2 * M * I * (x + 1)) + (4 + 2 * M * I * (80 * (x + 1) * (n + 1) ^ 2 * (k₀ + 1) ^ 2) +
      (x + 1) * (20 * (I + 1) ^ 2 * (M + 1) * (k₀ + 1) ^ 3 + 1)) ≤
      200 * (x + 1) * (n + 1) ^ 2 * (M + 1) * (I + 1) ^ 2 * (k₀ + 1) ^ 3 :=
    Nat.le.intro (k := 200*I^2*M*k₀^3*n^2*x + 200*I^2*M*k₀^3*n^2 + 400*I^2*M*k₀^3*n*x + 400*I^2*M*k₀^3*n + 180*I^2*M*k₀^3*x + 180*I^2*M*k₀^3 + 600*I^2*M*k₀^2*n^2*x + 600*I^2*M*k₀^2*n^2 + 1200*I^2*M*k₀^2*n*x + 1200*I^2*M*k₀^2*n + 540*I^2*M*k₀^2*x + 540*I^2*M*k₀^2 + 600*I^2*M*k₀*n^2*x + 600*I^2*M*k₀*n^2 + 1200*I^2*M*k₀*n*x + 1200*I^2*M*k₀*n + 540*I^2*M*k₀*x + 540*I^2*M*k₀ + 200*I^2*M*n^2*x + 200*I^2*M*n^2 + 400*I^2*M*n*x + 400*I^2*M*n + 180*I^2*M*x + 180*I^2*M + 200*I^2*k₀^3*n^2*x + 200*I^2*k₀^3*n^2 + 400*I^2*k₀^3*n*x + 400*I^2*k₀^3*n + 180*I^2*k₀^3*x + 180*I^2*k₀^3 + 600*I^2*k₀^2*n^2*x + 600*I^2*k₀^2*n^2 + 1200*I^2*k₀^2*n*x + 1200*I^2*k₀^2*n + 540*I^2*k₀^2*x + 540*I^2*k₀^2 + 600*I^2*k₀*n^2*x + 600*I^2*k₀*n^2 + 1200*I^2*k₀*n*x + 1200*I^2*k₀*n + 540*I^2*k₀*x + 540*I^2*k₀ + 200*I^2*n^2*x + 200*I^2*n^2 + 400*I^2*n*x + 400*I^2*n + 180*I^2*x + 180*I^2 + 400*I*M*k₀^3*n^2*x + 400*I*M*k₀^3*n^2 + 800*I*M*k₀^3*n*x + 800*I*M*k₀^3*n + 360*I*M*k₀^3*x + 360*I*M*k₀^3 + 1040*I*M*k₀^2*n^2*x + 1040*I*M*k₀^2*n^2 + 2080*I*M*k₀^2*n*x + 2080*I*M*k₀^2*n + 920*I*M*k₀^2*x + 920*I*M*k₀^2 + 880*I*M*k₀*n^2*x + 880*I*M*k₀*n^2 + 1760*I*M*k₀*n*x + 1760*I*M*k₀*n + 760*I*M*k₀*x + 760*I*M*k₀ + 240*I*M*n^2*x + 240*I*M*n^2 + 478*I*M*n*x + 478*I*M*n + 200*I*M*x + 200*I*M + 400*I*k₀^3*n^2*x + 400*I*k₀^3*n^2 + 800*I*k₀^3*n*x + 800*I*k₀^3*n + 360*I*k₀^3*x + 360*I*k₀^3 + 1200*I*k₀^2*n^2*x + 1200*I*k₀^2*n^2 + 2400*I*k₀^2*n*x + 2400*I*k₀^2*n + 1080*I*k₀^2*x + 1080*I*k₀^2 + 1200*I*k₀*n^2*x + 1200*I*k₀*n^2 + 2400*I*k₀*n*x + 2400*I*k₀*n + 1080*I*k₀*x + 1080*I*k₀ + 400*I*n^2*x + 400*I*n^2 + 800*I*n*x + 800*I*n + 360*I*x + 360*I + 200*M*k₀^3*n^2*x + 200*M*k₀^3*n^2 + 400*M*k₀^3*n*x + 400*M*k₀^3*n + 180*M*k₀^3*x + 180*M*k₀^3 + 600*M*k₀^2*n^2*x + 600*M*k₀^2*n^2 + 1200*M*k₀^2*n*x + 1200*M*k₀^2*n + 540*M*k₀^2*x + 540*M*k₀^2 + 600*M*k₀*n^2*x + 600*M*k₀*n^2 + 1200*M*k₀*n*x + 1200*M*k₀*n + 540*M*k₀*x + 540*M*k₀ + 200*M*n^2*x + 200*M*n^2 + 400*M*n*x + 400*M*n + 180*M*x + 180*M + 200*k₀^3*n^2*x + 200*k₀^3*n^2 + 400*k₀^3*n*x + 400*k₀^3*n + 180*k₀^3*x + 180*k₀^3 + 600*k₀^2*n^2*x + 600*k₀^2*n^2 + 1200*k₀^2*n*x + 1200*k₀^2*n + 540*k₀^2*x + 540*k₀^2 + 600*k₀*n^2*x + 600*k₀*n^2 + 1200*k₀*n*x + 1200*k₀*n + 540*k₀*x + 540*k₀ + 200*n^2*x + 200*n^2 + 400*n*x + 400*n + 179*x + 175) (by ring)
  refine le_trans (Nat.add_le_add_left (hd.trans (Nat.add_le_add_left hl2 _)) _) key
theorem lepskiiI_alg3_le (ℓ k : ℕ) (p : ℝ) (hk : 1 ≤ k) (hp : 0 < p) (hp2 : p ≤ 1 / 2) :
    (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) : ℝ) + 1 ≤ 11 * Real.log (1 / p) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : Real.log 2 ≤ Real.log (1 / p) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hp]; linarith)
  have hlog2 := Real.log_two_gt_d9
  have hpos : 0 < alg3BetaMin ℓ k p := by unfold alg3BetaMin; positivity
  have hle : alg3BetaMax k / alg3BetaMin ℓ k p ≤ 8 / p ^ 2 := by
    unfold alg3BetaMax alg3BetaMin
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ p / 2 ^ ℓ := by positivity
    nlinarith
  have hlogb : Real.logb 2 (alg3BetaMax k / alg3BetaMin ℓ k p) ≤ 3 + 2 * Real.log (1 / p) / Real.log 2 := by
    have hq : 0 < alg3BetaMax k / alg3BetaMin ℓ k p := by unfold alg3BetaMax; positivity
    calc Real.logb 2 (alg3BetaMax k / alg3BetaMin ℓ k p) ≤ Real.logb 2 (8 / p ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) hq hle
      _ = 3 + 2 * Real.log (1 / p) / Real.log 2 := by
          rw [Real.logb, show (8 : ℝ) / p ^ 2 = 2 ^ 3 * (1 / p) ^ 2 by field_simp; norm_num,
            Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
          field_simp
          push_cast; ring
  have hceil : (lepskiiI (alg3BetaMin ℓ k p) (alg3BetaMax k) : ℝ) < 3 + 2 * Real.log (1 / p) / Real.log 2 + 1 := by
    unfold lepskiiI
    have hnn : 0 ≤ 3 + 2 * Real.log (1 / p) / Real.log 2 := by
      have : 0 ≤ Real.log (1 / p) := by linarith
      positivity
    calc (⌈Real.logb 2 (alg3BetaMax k / alg3BetaMin ℓ k p)⌉₊ : ℝ)
        ≤ ⌈3 + 2 * Real.log (1 / p) / Real.log 2⌉₊ := by exact_mod_cast Nat.ceil_mono hlogb
      _ < _ := Nat.ceil_lt_add_one hnn
  have hlpos : 0 < Real.log 2 := by linarith
  have h5 : 5 ≤ 5 * Real.log (1 / p) / Real.log 2 := by
    rw [le_div_iff₀ hlpos]; linarith
  have h7 : 7 * Real.log (1 / p) / Real.log 2 ≤ 11 * Real.log (1 / p) := by
    rw [div_le_iff₀ hlpos]; nlinarith
  have : 3 + 2 * Real.log (1 / p) / Real.log 2 + 1 + 1 ≤ 7 * Real.log (1 / p) / Real.log 2 := by
    have e : 7 * Real.log (1 / p) / Real.log 2 = 5 * Real.log (1 / p) / Real.log 2 + 2 * Real.log (1 / p) / Real.log 2 := by ring
    linarith
  linarith
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
theorem alg4Stages_width_succ (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) (j : ℕ) :
    (alg4Stages ch n k M p δL rnd out (j + 1)).val.1 =
      if j < n ∧ k < 2 ^ (j + 1) then min k (2 * (alg4Stages ch n k M p δL rnd out j).val.1)
      else 2 * (alg4Stages ch n k M p δL rnd out j).val.1 := by
  rw [alg4Stages]
  simp only [val_bind]
  split_ifs <;> rfl
theorem alg4Stages_width (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) (hk : 1 ≤ k) :
    ∀ j, j ≤ n → (alg4Stages ch n k M p δL rnd out j).val.1 ≤ k ∧
      (alg4Stages ch n k M p δL rnd out j).val.1 ≤ 2 ^ j
  | 0, _ => by
    show (1 : ℕ) ≤ k ∧ (1 : ℕ) ≤ 2 ^ 0
    exact ⟨hk, by simp⟩
  | j + 1, hj => by
    have ih := alg4Stages_width ch n k M p δL rnd out hk j (by omega)
    rw [alg4Stages_width_succ]
    split_ifs with h
    · exact ⟨min_le_left _ _, (min_le_right _ _).trans (by rw [pow_succ]; omega)⟩
    · have : ¬ k < 2 ^ (j + 1) := fun h' => h ⟨by omega, h'⟩
      rw [pow_succ] at this ⊢
      omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem step_arith (n ℓ m M R I Ib w k mn : ℕ) (hlm : ℓ + m = n) (hw : w ≤ k) (hI : I ≤ Ib)
    (hR : R ≤ 2 * M * Ib) (hmn : mn ≤ k) :
    2 ^ ℓ * (2 ^ m * (2 * w * (1 + 1) + 1) + 1) +
      ((4 + R * (80 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (2 * w + 1) ^ 2) +
        2 ^ ℓ * (20 * (I + 1) ^ 2 * (M + 1) * (2 * w + 1) ^ 3 + 1)) +
      (2 ^ ℓ * ((2 * w) ^ 3 + 1 + 2 ^ m * (mn * (2 * w * 2 + 1) + 1) + 1) + 0)) ≤
      400 * 2 ^ n * (n + 1) ^ 2 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 := by
  calc _ ≤ 2 ^ ℓ * (2 ^ m * (2 * k * (1 + 1) + 1) + 1) +
      ((4 + 2 * M * Ib * (80 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (2 * k + 1) ^ 2) +
        2 ^ ℓ * (20 * (Ib + 1) ^ 2 * (M + 1) * (2 * k + 1) ^ 3 + 1)) +
      (2 ^ ℓ * ((2 * k) ^ 3 + 1 + 2 ^ m * (k * (2 * k * 2 + 1) + 1) + 1) + 0)) := by gcongr
    _ ≤ _ := by
      rw [show ℓ + m + 1 = n + 1 by omega]
      have hab : 2 ^ ℓ * 2 ^ m = 2 ^ n := by rw [← pow_add, hlm]
      have ha : 2 ^ ℓ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      generalize 2 ^ ℓ = a at hab ha ⊢
      generalize 2 ^ m = b at hab ⊢
      have e : a * (b * (2 * k * (1 + 1) + 1) + 1) +
          ((4 + 2 * M * Ib * (80 * a * b * (n + 1) ^ 2 * (2 * k + 1) ^ 2) +
            a * (20 * (Ib + 1) ^ 2 * (M + 1) * (2 * k + 1) ^ 3 + 1)) +
          (a * ((2 * k) ^ 3 + 1 + b * (k * (2 * k * 2 + 1) + 1) + 1) + 0)) =
          4 + a * (1 + 20 * (Ib + 1) ^ 2 * (M + 1) * (2 * k + 1) ^ 3 + 1 + (2 * k) ^ 3 + 2) +
          (a * b) * (4 * k + 1 + 160 * M * Ib * (n + 1) ^ 2 * (2 * k + 1) ^ 2 + k * (4 * k + 1) + 1) := by
        ring
      rw [e, hab]
      have h1 := Nat.mul_le_mul_right (1 + 20 * (Ib + 1) ^ 2 * (M + 1) * (2 * k + 1) ^ 3 + 1 + (2 * k) ^ 3 + 2) ha
      obtain ⟨x, hx⟩ : ∃ x, 2 ^ n = x + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
      rw [hx] at h1 ⊢
      have key : 4 + (x + 1) * (1 + 20 * (Ib + 1) ^ 2 * (M + 1) * (2 * k + 1) ^ 3 + 1 + (2 * k) ^ 3 + 2) +
          (x + 1) * (4 * k + 1 + 160 * M * Ib * (n + 1) ^ 2 * (2 * k + 1) ^ 2 + k * (4 * k + 1) + 1) ≤
          400 * (x + 1) * (n + 1) ^ 2 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 :=
        Nat.le.intro (k := 400*Ib^2*M*k^3*n^2*x + 400*Ib^2*M*k^3*n^2 + 800*Ib^2*M*k^3*n*x + 800*Ib^2*M*k^3*n + 240*Ib^2*M*k^3*x + 240*Ib^2*M*k^3 + 1200*Ib^2*M*k^2*n^2*x + 1200*Ib^2*M*k^2*n^2 + 2400*Ib^2*M*k^2*n*x + 2400*Ib^2*M*k^2*n + 960*Ib^2*M*k^2*x + 960*Ib^2*M*k^2 + 1200*Ib^2*M*k*n^2*x + 1200*Ib^2*M*k*n^2 + 2400*Ib^2*M*k*n*x + 2400*Ib^2*M*k*n + 1080*Ib^2*M*k*x + 1080*Ib^2*M*k + 400*Ib^2*M*n^2*x + 400*Ib^2*M*n^2 + 800*Ib^2*M*n*x + 800*Ib^2*M*n + 380*Ib^2*M*x + 380*Ib^2*M + 400*Ib^2*k^3*n^2*x + 400*Ib^2*k^3*n^2 + 800*Ib^2*k^3*n*x + 800*Ib^2*k^3*n + 240*Ib^2*k^3*x + 240*Ib^2*k^3 + 1200*Ib^2*k^2*n^2*x + 1200*Ib^2*k^2*n^2 + 2400*Ib^2*k^2*n*x + 2400*Ib^2*k^2*n + 960*Ib^2*k^2*x + 960*Ib^2*k^2 + 1200*Ib^2*k*n^2*x + 1200*Ib^2*k*n^2 + 2400*Ib^2*k*n*x + 2400*Ib^2*k*n + 1080*Ib^2*k*x + 1080*Ib^2*k + 400*Ib^2*n^2*x + 400*Ib^2*n^2 + 800*Ib^2*n*x + 800*Ib^2*n + 380*Ib^2*x + 380*Ib^2 + 800*Ib*M*k^3*n^2*x + 800*Ib*M*k^3*n^2 + 1600*Ib*M*k^3*n*x + 1600*Ib*M*k^3*n + 480*Ib*M*k^3*x + 480*Ib*M*k^3 + 1760*Ib*M*k^2*n^2*x + 1760*Ib*M*k^2*n^2 + 3520*Ib*M*k^2*n*x + 3520*Ib*M*k^2*n + 1280*Ib*M*k^2*x + 1280*Ib*M*k^2 + 1760*Ib*M*k*n^2*x + 1760*Ib*M*k*n^2 + 3520*Ib*M*k*n*x + 3520*Ib*M*k*n + 1520*Ib*M*k*x + 1520*Ib*M*k + 640*Ib*M*n^2*x + 640*Ib*M*n^2 + 1280*Ib*M*n*x + 1280*Ib*M*n + 600*Ib*M*x + 600*Ib*M + 800*Ib*k^3*n^2*x + 800*Ib*k^3*n^2 + 1600*Ib*k^3*n*x + 1600*Ib*k^3*n + 480*Ib*k^3*x + 480*Ib*k^3 + 2400*Ib*k^2*n^2*x + 2400*Ib*k^2*n^2 + 4800*Ib*k^2*n*x + 4800*Ib*k^2*n + 1920*Ib*k^2*x + 1920*Ib*k^2 + 2400*Ib*k*n^2*x + 2400*Ib*k*n^2 + 4800*Ib*k*n*x + 4800*Ib*k*n + 2160*Ib*k*x + 2160*Ib*k + 800*Ib*n^2*x + 800*Ib*n^2 + 1600*Ib*n*x + 1600*Ib*n + 760*Ib*x + 760*Ib + 400*M*k^3*n^2*x + 400*M*k^3*n^2 + 800*M*k^3*n*x + 800*M*k^3*n + 240*M*k^3*x + 240*M*k^3 + 1200*M*k^2*n^2*x + 1200*M*k^2*n^2 + 2400*M*k^2*n*x + 2400*M*k^2*n + 960*M*k^2*x + 960*M*k^2 + 1200*M*k*n^2*x + 1200*M*k*n^2 + 2400*M*k*n*x + 2400*M*k*n + 1080*M*k*x + 1080*M*k + 400*M*n^2*x + 400*M*n^2 + 800*M*n*x + 800*M*n + 380*M*x + 380*M + 400*k^3*n^2*x + 400*k^3*n^2 + 800*k^3*n*x + 800*k^3*n + 232*k^3*x + 232*k^3 + 1200*k^2*n^2*x + 1200*k^2*n^2 + 2400*k^2*n*x + 2400*k^2*n + 956*k^2*x + 956*k^2 + 1200*k*n^2*x + 1200*k*n^2 + 2400*k*n*x + 2400*k*n + 1075*k*x + 1075*k + 400*n^2*x + 400*n^2 + 800*n*x + 800*n + 374*x + 370) (by ring)
      omega
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
theorem alg4Stages_cost (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) (hk : 1 ≤ k) (Ib : ℕ)
    (hR : ∀ t, t < n → alg4Rounds n k M p t ≤ 2 * M * Ib)
    (hI : ∀ t, t < n →
      lepskiiI (alg3BetaMin (n - (t + 1)) k (p / 2 ^ (n - (t + 1)))) (alg3BetaMax k) ≤ Ib) :
    ∀ j, j < n → (alg4Stages ch n k M p δL rnd out j).cost ≤
      j * (400 * 2 ^ n * (n + 1) ^ 2 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3)
  | 0, _ => by simp [alg4Stages, cost_pure]
  | j + 1, hj => by
    have ih := alg4Stages_cost ch n k M p δL rnd out hk Ib hR hI j (by omega)
    have hw := (alg4Stages_width ch n k M p δL rnd out hk j (by omega)).1
    rw [alg4Stages]
    simp only [cost_bind, cost_tab, cost_op, cost_dite, cost_pure]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi, Fintype.card_fin,
      ZMod.card, Finset.prod_const, cost_eighC, cost_matMulC]
    split_ifs with h
    · refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
        (cost_alg3Decode_le _ _ _ _ _ _ _ _ _ _ _ _ _) _) _) _).trans ?_
      refine (add_le_add ih (step_arith n (n - (j + 1)) (j + 1) M _ _ Ib _ k _ (by omega) hw
        (hI j (by omega)) (hR j (by omega)) (min_le_left _ _))).trans ?_
      rw [add_mul, one_mul]
    · refine (add_le_add ih ((Nat.le_add_right _ _).trans (step_arith n (n - (j + 1)) (j + 1) M 0 0 Ib _ k 0
        (by omega) hw (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)))).trans ?_
      rw [add_mul, one_mul]
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem final_arith (n ℓ m M R I Ib w k : ℕ) (hlm : ℓ + m = n) (hw : w ≤ k) (hI : I ≤ Ib)
    (hR : R ≤ 2 * M * Ib) :
    2 ^ ℓ * (2 ^ m * (2 * w * (1 + 1) + 1) + 1) +
      ((4 + R * (80 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (2 * w + 1) ^ 2) +
        2 ^ ℓ * (20 * (I + 1) ^ 2 * (M + 1) * (2 * w + 1) ^ 3 + 1)) +
        ((2 * w) ^ 3 + 1 + (2 ^ m * (2 * w * 2 + 1) + (2 ^ n * (1 + 1) + 1)))) ≤
      400 * 2 ^ n * (n + 1) ^ 2 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 := by
  calc _ ≤ 2 ^ ℓ * (2 ^ m * (2 * k * (1 + 1) + 1) + 1) +
      ((4 + 2 * M * Ib * (80 * 2 ^ ℓ * 2 ^ m * (ℓ + m + 1) ^ 2 * (2 * k + 1) ^ 2) +
        2 ^ ℓ * (20 * (Ib + 1) ^ 2 * (M + 1) * (2 * k + 1) ^ 3 + 1)) +
        ((2 * k) ^ 3 + 1 + (2 ^ m * (2 * k * 2 + 1) + (2 ^ n * (1 + 1) + 1)))) := by gcongr
    _ ≤ _ := by
      rw [show ℓ + m + 1 = n + 1 by omega]
      have hab : 2 ^ ℓ * 2 ^ m = 2 ^ n := by rw [← pow_add, hlm]
      have ha : 2 ^ ℓ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hb : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      generalize 2 ^ ℓ = a at hab ha ⊢
      generalize 2 ^ m = b at hab hb ⊢
      have e : a * (b * (2 * k * (1 + 1) + 1) + 1) +
          ((4 + 2 * M * Ib * (80 * a * b * (n + 1) ^ 2 * (2 * k + 1) ^ 2) +
            a * (20 * (Ib + 1) ^ 2 * (M + 1) * (2 * k + 1) ^ 3 + 1)) +
            ((2 * k) ^ 3 + 1 + (b * (2 * k * 2 + 1) + (2 ^ n * (1 + 1) + 1)))) =
          (4 + (2 * k) ^ 3 + 1 + 1) + a * (1 + 20 * (Ib + 1) ^ 2 * (M + 1) * (2 * k + 1) ^ 3 + 1) +
          b * (4 * k + 1) + (a * b) * (4 * k + 1 + 160 * M * Ib * (n + 1) ^ 2 * (2 * k + 1) ^ 2) +
          2 ^ n * 2 := by
        ring
      rw [e, hab]
      have h1 := Nat.mul_le_mul_right (1 + 20 * (Ib + 1) ^ 2 * (M + 1) * (2 * k + 1) ^ 3 + 1) ha
      have h2 := Nat.mul_le_mul_right (4 * k + 1) hb
      obtain ⟨x, hx⟩ : ∃ x, 2 ^ n = x + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
      rw [hx] at h1 h2 ⊢
      have key : 4 + (2 * k) ^ 3 + 1 + 1 + (x + 1) * (1 + 20 * (Ib + 1) ^ 2 * (M + 1) * (2 * k + 1) ^ 3 + 1) +
          (x + 1) * (4 * k + 1) + (x + 1) * (4 * k + 1 + 160 * M * Ib * (n + 1) ^ 2 * (2 * k + 1) ^ 2) +
          (x + 1) * 2 ≤
          400 * (x + 1) * (n + 1) ^ 2 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 :=
        Nat.le.intro (k := 400*Ib^2*M*k^3*n^2*x + 400*Ib^2*M*k^3*n^2 + 800*Ib^2*M*k^3*n*x + 800*Ib^2*M*k^3*n + 240*Ib^2*M*k^3*x + 240*Ib^2*M*k^3 + 1200*Ib^2*M*k^2*n^2*x + 1200*Ib^2*M*k^2*n^2 + 2400*Ib^2*M*k^2*n*x + 2400*Ib^2*M*k^2*n + 960*Ib^2*M*k^2*x + 960*Ib^2*M*k^2 + 1200*Ib^2*M*k*n^2*x + 1200*Ib^2*M*k*n^2 + 2400*Ib^2*M*k*n*x + 2400*Ib^2*M*k*n + 1080*Ib^2*M*k*x + 1080*Ib^2*M*k + 400*Ib^2*M*n^2*x + 400*Ib^2*M*n^2 + 800*Ib^2*M*n*x + 800*Ib^2*M*n + 380*Ib^2*M*x + 380*Ib^2*M + 400*Ib^2*k^3*n^2*x + 400*Ib^2*k^3*n^2 + 800*Ib^2*k^3*n*x + 800*Ib^2*k^3*n + 240*Ib^2*k^3*x + 240*Ib^2*k^3 + 1200*Ib^2*k^2*n^2*x + 1200*Ib^2*k^2*n^2 + 2400*Ib^2*k^2*n*x + 2400*Ib^2*k^2*n + 960*Ib^2*k^2*x + 960*Ib^2*k^2 + 1200*Ib^2*k*n^2*x + 1200*Ib^2*k*n^2 + 2400*Ib^2*k*n*x + 2400*Ib^2*k*n + 1080*Ib^2*k*x + 1080*Ib^2*k + 400*Ib^2*n^2*x + 400*Ib^2*n^2 + 800*Ib^2*n*x + 800*Ib^2*n + 380*Ib^2*x + 380*Ib^2 + 800*Ib*M*k^3*n^2*x + 800*Ib*M*k^3*n^2 + 1600*Ib*M*k^3*n*x + 1600*Ib*M*k^3*n + 480*Ib*M*k^3*x + 480*Ib*M*k^3 + 1760*Ib*M*k^2*n^2*x + 1760*Ib*M*k^2*n^2 + 3520*Ib*M*k^2*n*x + 3520*Ib*M*k^2*n + 1280*Ib*M*k^2*x + 1280*Ib*M*k^2 + 1760*Ib*M*k*n^2*x + 1760*Ib*M*k*n^2 + 3520*Ib*M*k*n*x + 3520*Ib*M*k*n + 1520*Ib*M*k*x + 1520*Ib*M*k + 640*Ib*M*n^2*x + 640*Ib*M*n^2 + 1280*Ib*M*n*x + 1280*Ib*M*n + 600*Ib*M*x + 600*Ib*M + 800*Ib*k^3*n^2*x + 800*Ib*k^3*n^2 + 1600*Ib*k^3*n*x + 1600*Ib*k^3*n + 480*Ib*k^3*x + 480*Ib*k^3 + 2400*Ib*k^2*n^2*x + 2400*Ib*k^2*n^2 + 4800*Ib*k^2*n*x + 4800*Ib*k^2*n + 1920*Ib*k^2*x + 1920*Ib*k^2 + 2400*Ib*k*n^2*x + 2400*Ib*k*n^2 + 4800*Ib*k*n*x + 4800*Ib*k*n + 2160*Ib*k*x + 2160*Ib*k + 800*Ib*n^2*x + 800*Ib*n^2 + 1600*Ib*n*x + 1600*Ib*n + 760*Ib*x + 760*Ib + 400*M*k^3*n^2*x + 400*M*k^3*n^2 + 800*M*k^3*n*x + 800*M*k^3*n + 240*M*k^3*x + 240*M*k^3 + 1200*M*k^2*n^2*x + 1200*M*k^2*n^2 + 2400*M*k^2*n*x + 2400*M*k^2*n + 960*M*k^2*x + 960*M*k^2 + 1200*M*k*n^2*x + 1200*M*k*n^2 + 2400*M*k*n*x + 2400*M*k*n + 1080*M*k*x + 1080*M*k + 400*M*n^2*x + 400*M*n^2 + 800*M*n*x + 800*M*n + 380*M*x + 380*M + 400*k^3*n^2*x + 400*k^3*n^2 + 800*k^3*n*x + 800*k^3*n + 240*k^3*x + 232*k^3 + 1200*k^2*n^2*x + 1200*k^2*n^2 + 2400*k^2*n*x + 2400*k^2*n + 960*k^2*x + 960*k^2 + 1200*k*n^2*x + 1200*k*n^2 + 2400*k*n*x + 2400*k*n + 1072*k*x + 1072*k + 400*n^2*x + 400*n^2 + 800*n*x + 800*n + 374*x + 368) (by ring)
      omega
theorem alg4Final_cost (ch : SpectralChooser) (n k M : ℕ) (p δL : ℝ)
    (rnd : Alg4Rand n k M p) (out : Alg4Copy n k M p → Bits n) (hn : 0 < n) (hk : 1 ≤ k) (Ib : ℕ)
    (hR : ∀ t, t < n → alg4Rounds n k M p t ≤ 2 * M * Ib)
    (hI : ∀ t, t < n →
      lepskiiI (alg3BetaMin (n - (t + 1)) k (p / 2 ^ (n - (t + 1)))) (alg3BetaMax k) ≤ Ib) :
    (alg4Final ch n k M p δL rnd out).cost ≤
      n * (400 * 2 ^ n * (n + 1) ^ 2 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3) := by
  have hs := alg4Stages_cost ch n k M p δL rnd out hk Ib hR hI (n - 1) (by omega)
  have hw := (alg4Stages_width ch n k M p δL rnd out hk (n - 1) (by omega)).1
  simp only [alg4Final, cost_bind, cost_tab, cost_op, dif_pos hn]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi, Fintype.card_fin,
      ZMod.card, Finset.prod_const, cost_eighC, cost_mulVecC]
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
        (cost_alg3Decode_le _ _ _ _ _ _ _ _ _ _ _ _ _) _) _) _).trans ?_
  refine (add_le_add hs (final_arith n (n - (n - 1 + 1)) (n - 1 + 1) M _ _ Ib _ k (by omega) hw
        (hI (n - 1) (by omega)) (hR (n - 1) (by omega)))).trans ?_
  have : n = n - 1 + 1 := by omega
  conv_rhs => rw [this]
  rw [add_mul, one_mul]
  rw [← this]
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
set_option allowUnsafeReducibility true
attribute [local reducible] Matrix
theorem card_alg4Copy_le (n k M Ib : ℕ) (p : ℝ)
    (hR : ∀ t, t < n → alg4Rounds n k M p t ≤ 2 * M * Ib) :
    Fintype.card (Alg4Copy n k M p) ≤ n * (2 * M * Ib * 2 ^ n) := by
  rw [Fintype.card_sigma]
  calc ∑ t : Fin n, Fintype.card (Fin (alg4Rounds n k M p t) × Bits (t.val + 1) × Bits (n - (t.val + 1)))
      ≤ ∑ _t : Fin n, 2 * M * Ib * 2 ^ n := by
        apply Finset.sum_le_sum
        intro t _
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, ZMod.card, Finset.prod_const,
          Finset.card_univ]
        rw [← pow_add, show t.val + 1 + (n - (t.val + 1)) = n by omega]
        exact Nat.mul_le_mul_right _ (hR t t.isLt)
    _ = _ := by simp
theorem alg4_runTime_nat (ch : SpectralChooser) (CM : ℝ) (n : ℕ) (Δ η ε δ : ℝ)
    (hn : 1 ≤ n) (hc : ¬ (1 ≤ ε ∨ 1 ≤ δ)) (hk : 1 ≤ alg4k n Δ η ε) (Ib : ℕ)
    (hR : ∀ t, t < n → alg4Rounds n (alg4k n Δ η ε) (alg4M CM n Δ η ε δ) (alg4p n Δ ε) t ≤
      2 * alg4M CM n Δ η ε δ * Ib)
    (hI : ∀ t, t < n → lepskiiI (alg3BetaMin (n - (t + 1)) (alg4k n Δ η ε)
      (alg4p n Δ ε / 2 ^ (n - (t + 1)))) (alg3BetaMax (alg4k n Δ η ε)) ≤ Ib) :
    ∀ (r : (alg4 ch CM n Δ η ε δ).Rand) (y : (alg4 ch CM n Δ η ε δ).Copy → Bits n),
      (alg4 ch CM n Δ η ε δ).runTime r y ≤ 408 * 2 ^ n * (n + 1) ^ 3 * (alg4M CM n Δ η ε δ + 1) *
        (Ib + 1) ^ 2 * (alg4k n Δ η ε + 1) ^ 3 := by
  unfold alg4
  rw [if_neg hc]
  intro r y
  simp only [PauliProtocol.runTime, PauliProtocol.copies]
  rw [Fintype.card_congr' (β := Alg4Copy n (alg4k n Δ η ε) (alg4M CM n Δ η ε δ) (alg4p n Δ ε)) rfl]
  simp only [cost_bind, cost_op]
  have hcard := card_alg4Copy_le n (alg4k n Δ η ε) (alg4M CM n Δ η ε δ) Ib (alg4p n Δ ε) hR
  have hf := alg4Final_cost ch n (alg4k n Δ η ε) (alg4M CM n Δ η ε δ) (alg4p n Δ ε) (δ / n) r y
    (by omega) hk Ib hR hI
  simp only [val_op] at hf ⊢
  generalize (alg4Final ch n _ _ (alg4p n Δ ε) (δ / ↑n) r y).cost = F at hf ⊢
  generalize Fintype.card (Alg4Copy n _ _ (alg4p n Δ ε)) = c at hcard ⊢
  clear r y hR hI
  generalize alg4k n Δ η ε = k at hcard hf hk ⊢
  generalize alg4M CM n Δ η ε δ = M at hcard hf ⊢
  have h1 := Nat.mul_le_mul_left n hcard
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  generalize 2 ^ n = N at *
  have hX : 1 ≤ (Ib + 1) ^ 2 * (k + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb1 : n * (n * (2 * M * Ib * N)) ≤ 2 * N * (n + 1) ^ 3 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 := by
    have e1 : n * n ≤ (n + 1) ^ 3 := by
      calc n * n ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (n + 1) * (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ = _ := by ring
    have e2 : M * Ib ≤ (M + 1) * ((Ib + 1) ^ 2 * (k + 1) ^ 3) := by
      apply Nat.mul_le_mul (by omega)
      calc Ib ≤ Ib + 1 := by omega
        _ ≤ (Ib + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ (Ib + 1) ^ 2 * (k + 1) ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
    calc n * (n * (2 * M * Ib * N)) = 2 * N * (n * n) * (M * Ib) := by ring
      _ ≤ 2 * N * (n + 1) ^ 3 * ((M + 1) * ((Ib + 1) ^ 2 * (k + 1) ^ 3)) := by gcongr
      _ = _ := by ring
  have hb2 : n * (400 * N * (n + 1) ^ 2 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3) ≤
      400 * N * (n + 1) ^ 3 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 := by
    calc _ = 400 * N * (n * (n + 1) ^ 2) * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 := by ring
      _ ≤ 400 * N * ((n + 1) * (n + 1) ^ 2) * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 := by gcongr; omega
      _ = _ := by ring
  have hb3 : 6 ≤ 6 * N * (n + 1) ^ 3 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 := by
    have : 1 ≤ N * (n + 1) ^ 3 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 6 = 6 * 1 := rfl
      _ ≤ 6 * (N * (n + 1) ^ 3 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3) := Nat.mul_le_mul_left 6 this
      _ = _ := by ring
  have e : 408 * N * (n + 1) ^ 3 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 =
      2 * N * (n + 1) ^ 3 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 +
      400 * N * (n + 1) ^ 3 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 +
      6 * N * (n + 1) ^ 3 * (M + 1) * (Ib + 1) ^ 2 * (k + 1) ^ 3 := by ring
  rw [e]
  omega
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
theorem lepskiiI_layer_le (ℓ n k : ℕ) (p : ℝ) (hp : 0 < p) (hk : 1 ≤ k) (hl : ℓ ≤ n) :
    lepskiiI (alg3BetaMin ℓ k (p / 2 ^ ℓ)) (alg3BetaMax k) ≤ ⌈3 + 2 * (n : ℝ) + Real.logb 2 (1 / p)⌉₊ := by
  unfold lepskiiI
  apply Nat.ceil_mono
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hpos : 0 < alg3BetaMax k / alg3BetaMin ℓ k (p / 2 ^ ℓ) := by
    unfold alg3BetaMax alg3BetaMin; positivity
  have hle : alg3BetaMax k / alg3BetaMin ℓ k (p / 2 ^ ℓ) ≤ 2 ^ (3 + 2 * ℓ) * (1 / p) := by
    unfold alg3BetaMax alg3BetaMin
    rw [div_le_iff₀ (by positivity)]
    have e : (2 : ℝ) ^ (3 + 2 * ℓ) * (1 / p) * (3 * k * ((p / 2 ^ ℓ) ^ 2 + p / 2 ^ ℓ / 2 ^ ℓ)) =
        24 * k * (p / 2 ^ ℓ) ^ 2 * 2 ^ (2 * ℓ) / p + 24 * k := by
      rw [pow_add, pow_mul']; field_simp; ring
    rw [e]
    have : 0 ≤ 24 * (k : ℝ) * (p / 2 ^ ℓ) ^ 2 * 2 ^ (2 * ℓ) / p := by positivity
    linarith
  calc Real.logb 2 (alg3BetaMax k / alg3BetaMin ℓ k (p / 2 ^ ℓ))
      ≤ Real.logb 2 (2 ^ (3 + 2 * ℓ) * (1 / p)) := Real.logb_le_logb_of_le (by norm_num) hpos hle
    _ = (3 + 2 * ℓ : ℕ) + Real.logb 2 (1 / p) := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    _ ≤ 3 + 2 * (n : ℝ) + Real.logb 2 (1 / p) := by
      have : (ℓ : ℝ) ≤ n := by exact_mod_cast hl
      push_cast; linarith
theorem alg4Rounds_le (n k M : ℕ) (p : ℝ) (hp : 0 < p) (hk : 1 ≤ k) (t : ℕ) (ht : t < n) :
    alg4Rounds n k M p t ≤ 2 * M * ⌈3 + 2 * (n : ℝ) + Real.logb 2 (1 / p)⌉₊ := by
  unfold alg4Rounds
  split_ifs
  · exact Nat.mul_le_mul_left _ (lepskiiI_layer_le (n - (t + 1)) n k p hp hk (by omega))
  · exact Nat.zero_le _
theorem polylogL_ge (n : ℕ) (Δ η ε : ℝ) (hΔ : 0 < Δ) (hε : 0 < ε) (hη : 0 ≤ η) :
    (n : ℝ) ≤ polylogL n Δ η ε ∧ 0 ≤ Real.log (2 + 1 / ε) ∧ 0 ≤ Real.log (2 + 1 / Δ) ∧
      0 ≤ Real.log (2 + η) := by
  have a1 : 0 ≤ Real.log (2 + 1 / ε) := Real.log_nonneg (by have : 0 < 1 / ε := (by positivity); linarith)
  have a2 : 0 ≤ Real.log (2 + 1 / Δ) := Real.log_nonneg (by have : 0 < 1 / Δ := (by positivity); linarith)
  have a3 : 0 ≤ Real.log (2 + η) := Real.log_nonneg (by linarith)
  refine ⟨?_, a1, a2, a3⟩
  unfold polylogL; linarith
theorem Ib_real_le (n : ℕ) (Δ η ε : ℝ) (hn : 1 ≤ n) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hη : ε ≤ η) :
    (⌈3 + 2 * (n : ℝ) + Real.logb 2 (1 / alg4p n Δ ε)⌉₊ : ℝ) + 1 ≤ 9 * polylogL n Δ η ε := by
  obtain ⟨hnL, a1, a2, a3⟩ := polylogL_ge n Δ η ε hΔ hε (by linarith)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 := Real.log_two_gt_d9
  have hl2 : 0 < Real.log 2 := by linarith
  have hq : 1 / alg4p n Δ ε = n * (1 / ε) * (1 / Δ) := by unfold alg4p; field_simp
  have hlogq : Real.log (1 / alg4p n Δ ε) ≤ polylogL n Δ η ε := by
    rw [hq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have b1 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have b2 : Real.log (1 / ε) ≤ Real.log (2 + 1 / ε) :=
      Real.log_le_log (by positivity) (by linarith)
    have b3 : Real.log (1 / Δ) ≤ Real.log (2 + 1 / Δ) :=
      Real.log_le_log (by positivity) (by linarith)
    unfold polylogL; linarith
  have hlogq0 : 0 ≤ Real.log (1 / alg4p n Δ ε) := by
    rw [hq]
    apply Real.log_nonneg
    have : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have : 1 ≤ 1 / Δ := by rw [le_div_iff₀ hΔ]; linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ n * (1 / ε) * (1 / Δ) := by gcongr
  have hx0 : 0 ≤ 3 + 2 * (n : ℝ) + Real.logb 2 (1 / alg4p n Δ ε) := by
    unfold Real.logb; have := div_nonneg hlogq0 hl2.le; positivity
  have hc := Nat.ceil_lt_add_one hx0
  have hlb : Real.logb 2 (1 / alg4p n Δ ε) ≤ 1.45 * polylogL n Δ η ε := by
    unfold Real.logb
    rw [div_le_iff₀ hl2]
    nlinarith
  linarith
end TimeLib
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA
namespace TimeLib
open MITMSynthesis
theorem confD_ge (δ : ℝ) (hδ : 0 < δ) : 0.6931471803 < confD δ := by
  unfold confD
  have h := Real.log_two_gt_d9
  have : Real.log 2 ≤ Real.log (2 + 1 / δ) :=
    Real.log_le_log (by norm_num) (by have : 0 < 1 / δ := (by positivity); linarith)
  linarith
theorem alg4k_real_le (n : ℕ) (Δ η ε : ℝ) (hn : 1 ≤ n) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hε : 0 < ε)
    (hη : ε ≤ η) :
    1 ≤ alg4k n Δ η ε ∧ 1 ≤ η / (Δ * ε) ∧
    (alg4k n Δ η ε : ℝ) + 1 ≤ 3 * polylogL n Δ η ε * (η / (Δ * ε)) := by
  obtain ⟨hnL, -⟩ := polylogL_ge n Δ η ε hΔ hε (by linarith)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 1 ≤ η / (Δ * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have e : (n : ℝ) * η / (Δ * ε) = n * (η / (Δ * ε)) := by ring
  have hnX : 1 ≤ (n : ℝ) * (η / (Δ * ε)) := by nlinarith
  refine ⟨?_, hX, ?_⟩
  · unfold alg4k; rw [Nat.one_le_ceil_iff, e]; linarith
  · unfold alg4k
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ n * η / (Δ * ε) by rw [e]; linarith)
    rw [e] at hc
    have : (n : ℝ) * (η / (Δ * ε)) ≤ polylogL n Δ η ε * (η / (Δ * ε)) :=
      mul_le_mul_of_nonneg_right hnL (by linarith)
    rw [e]
    linarith
theorem logZ_le (n : ℕ) (Δ η ε δ : ℝ) (hn : 1 ≤ n) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hη : ε ≤ η) (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ Real.log ((n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ)) ∧
    Real.log ((n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ)) ≤ 13 * polylogL n Δ η ε * confD δ := by
  obtain ⟨hnL, a1, a2, a3⟩ := polylogL_ge n Δ η ε hΔ hε (by linarith)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD := confD_ge δ hδ
  have hη0 : 0 < η := by linarith
  constructor
  · apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity), one_mul]
    have h1 : Δ ^ 2 ≤ 1 := pow_le_one₀ hΔ.le hΔ1
    have h2 : ε ^ 2 ≤ ε := by nlinarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hnR
    calc Δ ^ 2 * ε ^ 2 * δ ≤ 1 * ε * 1 := by gcongr
      _ = ε := by ring
      _ ≤ η := hη
      _ = 1 * η := by ring
      _ ≤ (n : ℝ) ^ 3 * η := by gcongr
  · have hZ : (n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ) ≤
        (n : ℝ) ^ 3 * (2 + η) * (2 + 1 / Δ) ^ 2 * (2 + 1 / ε) ^ 2 * (2 + 1 / δ) := by
      have e : (n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ) = (n : ℝ) ^ 3 * η * (1 / Δ) ^ 2 * (1 / ε) ^ 2 * (1 / δ) := by
        field_simp
      rw [e]
      have : 0 ≤ 1 / Δ := by positivity
      have : 0 ≤ 1 / ε := by positivity
      have : 0 ≤ 1 / δ := by positivity
      gcongr <;> linarith
    have hpos : 0 < (n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ) := by positivity
    have hl := Real.log_le_log hpos hZ
    have q1 : (0 : ℝ) < 2 + η := by linarith
    have q2 : (0 : ℝ) < 2 + 1 / Δ := by have : 0 < 1 / Δ := (by positivity); linarith
    have q3 : (0 : ℝ) < 2 + 1 / ε := by have : 0 < 1 / ε := (by positivity); linarith
    have q4 : (0 : ℝ) < 2 + 1 / δ := by have : 0 < 1 / δ := (by positivity); linarith
    rw [Real.log_mul (by positivity) q4.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) q1.ne',
      Real.log_pow, Real.log_pow, Real.log_pow] at hl
    have b1 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hL : Real.log (2 + η) + 2 * Real.log (2 + 1 / Δ) + 2 * Real.log (2 + 1 / ε) + 3 * n ≤
        8 * polylogL n Δ η ε := by unfold polylogL; linarith
    have hL1 : 1 ≤ polylogL n Δ η ε := by linarith
    unfold confD at hD ⊢
    push_cast at hl
    nlinarith
theorem alg4M_real_le (CM : ℝ) (n : ℕ) (Δ η ε δ : ℝ) (hn : 1 ≤ n) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hη : ε ≤ η) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (alg4M CM n Δ η ε δ : ℝ) + 1 ≤ (13 * |CM| + 3) * polylogL n Δ η ε ^ 6 * (η / (Δ * ε)) ^ 2 *
      (1 / (Δ * ε)) * confD δ := by
  obtain ⟨hnL, -⟩ := polylogL_ge n Δ η ε hΔ hε (by linarith)
  obtain ⟨-, hX, -⟩ := alg4k_real_le n Δ η ε hn hΔ hΔ1 hε hη
  obtain ⟨hZ0, hZ⟩ := logZ_le n Δ η ε δ hn hΔ hΔ1 hε hε1 hη hδ hδ1
  have hD := confD_ge δ hδ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL1 : 1 ≤ polylogL n Δ η ε := by linarith
  have hY : 1 ≤ 1 / (Δ * ε) := by
    rw [le_div_iff₀ (by positivity), one_mul]; nlinarith
  set L := polylogL n Δ η ε
  set X := η / (Δ * ε)
  set Y := 1 / (Δ * ε)
  set D := confD δ
  set lZ := Real.log ((n : ℝ) ^ 3 * η / (Δ ^ 2 * ε ^ 2 * δ))
  have eA : (n : ℝ) ^ 5 * η ^ 2 / (Δ ^ 3 * ε ^ 3) = (n : ℝ) ^ 5 * X ^ 2 * Y := by
    simp only [X, Y]; field_simp
  have hM : (alg4M CM n Δ η ε δ : ℝ) < |CM| * ((n : ℝ) ^ 5 * X ^ 2 * Y) * lZ + 1 := by
    unfold alg4M
    rw [eA]
    calc (⌈CM * ((n : ℝ) ^ 5 * X ^ 2 * Y) * lZ⌉₊ : ℝ) ≤ ⌈|CM * ((n : ℝ) ^ 5 * X ^ 2 * Y) * lZ|⌉₊ := by
          exact_mod_cast Nat.ceil_mono (le_abs_self _)
      _ < |CM * ((n : ℝ) ^ 5 * X ^ 2 * Y) * lZ| + 1 := Nat.ceil_lt_add_one (abs_nonneg _)
      _ = _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 5 * X ^ 2 * Y),
          abs_of_nonneg hZ0]
  have h1 : |CM| * ((n : ℝ) ^ 5 * X ^ 2 * Y) * lZ ≤ |CM| * (L ^ 5 * X ^ 2 * Y) * (13 * L * D) := by
    have : (n : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by positivity) hnL 5
    gcongr
  have hQ : 1 ≤ L ^ 6 * X ^ 2 * Y := by
    have a : 1 ≤ L ^ 6 := one_le_pow₀ hL1
    have b : 1 ≤ X ^ 2 := one_le_pow₀ hX
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ L ^ 6 * X ^ 2 * Y := by gcongr
  have h2 : 2 ≤ 3 * (L ^ 6 * X ^ 2 * Y) * D := by nlinarith
  have e2 : |CM| * (L ^ 5 * X ^ 2 * Y) * (13 * L * D) = 13 * |CM| * (L ^ 6 * X ^ 2 * Y) * D := by ring
  have e3 : (13 * |CM| + 3) * L ^ 6 * X ^ 2 * Y * D =
      13 * |CM| * (L ^ 6 * X ^ 2 * Y) * D + 3 * (L ^ 6 * X ^ 2 * Y) * D := by ring
  rw [e3]
  linarith
end TimeLib
end QuantumOnePCA369.PauliPCA
open QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ CM : ℝ, ∃ C a : ℝ, ∀ (ch : SpectralChooser) (n : ℕ) (Δ η ε δ : ℝ),
      1 ≤ n → 0 < Δ → Δ ≤ 1 → 0 < ε → ε ≤ η → 0 < δ →
      ∀ (r : (alg4 ch CM n Δ η ε δ).Rand) (y : (alg4 ch CM n Δ η ε δ).Copy → Bits n),
        ((alg4 ch CM n Δ η ε δ).runTime r y : ℝ) ≤
          C * ⌈(2 : ℝ) ^ n / (Δ * ε) * (η / (Δ * ε)) ^ a * polylogL n Δ η ε ^ a * confD δ⌉₊ := by
  intro CM
  refine ⟨10000000 * (13 * |CM| + 3), 14, ?_⟩
  intro ch n Δ η ε δ hn hΔ hΔ1 hε hη hδ
  obtain ⟨hnL, -⟩ := TimeLib.polylogL_ge n Δ η ε hΔ hε (by linarith)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL1 : 1 ≤ polylogL n Δ η ε := by linarith
  have hD := TimeLib.confD_ge δ hδ
  rw [show (η / (Δ * ε)) ^ (14 : ℝ) = (η / (Δ * ε)) ^ (14 : ℕ) by rw [← Real.rpow_natCast]; norm_num,
    show polylogL n Δ η ε ^ (14 : ℝ) = polylogL n Δ η ε ^ (14 : ℕ) by rw [← Real.rpow_natCast]; norm_num]
  set L := polylogL n Δ η ε with hLdef
  set D := confD δ with hDdef
  have hC0 : (0 : ℝ) ≤ 10000000 * (13 * |CM| + 3) := by positivity
  have hT0 : 0 < (2 : ℝ) ^ n / (Δ * ε) * (η / (Δ * ε)) ^ 14 * L ^ 14 * D := by
    have : 0 < η := by linarith
    have : 0 < D := by linarith
    positivity
  by_cases hc : 1 ≤ ε ∨ 1 ≤ δ
  · unfold alg4
    rw [if_pos hc]
    intro r y
    have h3 : ((PauliProtocol.runTime _ r y : ℕ) : ℝ) = 3 := by
      simp only [PauliProtocol.runTime, PauliProtocol.copies, Fintype.card_eq_zero, mul_zero, zero_add]
      rw [show (do
          let _ ← op (decide (1 ≤ ε))
          let _ ← op (decide (1 ≤ δ))
          op (VecDesc.basis 0) : MITMSynthesis.Timed (VecDesc n)).cost = 3 from rfl]
      norm_num
    rw [h3]
    have hc1 : (1 : ℝ) ≤ ⌈(2 : ℝ) ^ n / (Δ * ε) * (η / (Δ * ε)) ^ 14 * L ^ 14 * D⌉₊ := by
      exact_mod_cast Nat.one_le_ceil_iff.mpr hT0
    have : (3 : ℝ) ≤ 10000000 * (13 * |CM| + 3) := by
      have := abs_nonneg CM; nlinarith
    nlinarith
  · have hε1 : ε < 1 := by by_contra h; exact hc (Or.inl (not_lt.mp h))
    have hδ1 : δ < 1 := by by_contra h; exact hc (Or.inr (not_lt.mp h))
    obtain ⟨hk, hX, hkR⟩ := TimeLib.alg4k_real_le n Δ η ε hn hΔ hΔ1 hε hη
    have hp : 0 < alg4p n Δ ε := by unfold alg4p; positivity
    have hnat := TimeLib.alg4_runTime_nat ch CM n Δ η ε δ hn hc hk
      ⌈3 + 2 * (n : ℝ) + Real.logb 2 (1 / alg4p n Δ ε)⌉₊
      (fun t ht => TimeLib.alg4Rounds_le n _ _ _ hp hk t ht)
      (fun t ht => TimeLib.lepskiiI_layer_le _ n _ _ hp hk (by omega))
    have hIb := TimeLib.Ib_real_le n Δ η ε hn hΔ hΔ1 hε hε1 hη
    have hM := TimeLib.alg4M_real_le CM n Δ η ε δ hn hΔ hΔ1 hε hε1 hη hδ hδ1
    intro r y
    have h := hnat r y
    have hR : ((alg4 ch CM n Δ η ε δ).runTime r y : ℝ) ≤ 408 * 2 ^ n * ((n : ℝ) + 1) ^ 3 *
        ((alg4M CM n Δ η ε δ : ℝ) + 1) *
        ((⌈3 + 2 * (n : ℝ) + Real.logb 2 (1 / alg4p n Δ ε)⌉₊ : ℝ) + 1) ^ 2 *
        ((alg4k n Δ η ε : ℝ) + 1) ^ 3 := by exact_mod_cast h
    rw [← hLdef] at hIb hM hkR
    rw [← hDdef] at hM
    set X := η / (Δ * ε)
    set Y := 1 / (Δ * ε)
    have hY : 0 ≤ Y := by positivity
    have hn1 : (n : ℝ) + 1 ≤ 2 * L := by linarith
    have hX5 : X ^ 5 ≤ X ^ 14 := pow_le_pow_right₀ hX (by norm_num)
    have hfin : ((alg4 ch CM n Δ η ε δ).runTime r y : ℝ) ≤
        10000000 * (13 * |CM| + 3) * ((2 : ℝ) ^ n / (Δ * ε) * X ^ 14 * L ^ 14 * D) := by
      calc ((alg4 ch CM n Δ η ε δ).runTime r y : ℝ)
          ≤ 408 * 2 ^ n * (2 * L) ^ 3 * ((13 * |CM| + 3) * L ^ 6 * X ^ 2 * Y * D) * (9 * L) ^ 2 *
            (3 * L * X) ^ 3 := by
            refine hR.trans ?_
            gcongr
          _ = 7138368 * (13 * |CM| + 3) * (2 ^ n * Y * D * L ^ 14) * X ^ 5 := by ring
          _ ≤ 10000000 * (13 * |CM| + 3) * (2 ^ n * Y * D * L ^ 14) * X ^ 14 := by
            have : 0 ≤ 2 ^ n * Y * D * L ^ 14 := by
              have : 0 < D := by linarith
              positivity
            gcongr
            norm_num
          _ = _ := by simp only [Y]; ring
    refine hfin.trans ?_
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hC0
