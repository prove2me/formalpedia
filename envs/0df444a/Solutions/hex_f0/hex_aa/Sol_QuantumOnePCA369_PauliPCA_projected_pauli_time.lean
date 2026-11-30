-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.projected_pauli_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:44:51.687047+00:00
-- url     : https://prove2.me/submissions/ea43f3fe-f278-4a5b-afc7-f184d965ad48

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
open QuantumOnePCA369.PauliPCA in
theorem solution :
    ∃ C : ℝ, ∀ (n ℓ m k k₀ R : ℕ) (A : Fin R → SymF2 m) (c : Fin R → Bits m)
      (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ),
      ℓ + m = n → 1 ≤ k → k₀ ≤ 2 * k →
      ((alg2 ℓ m k₀ R A c U).cost : ℝ) ≤ C * 2 ^ n * (n + 1) ^ 2 * k ^ 2 * R := by
  refine ⟨360, ?_⟩
  intro n ℓ m k k₀ R A c U hn hk hk0
  have h := QuantumOnePCA369.PauliPCA.TimeLib.cost_alg2_le n ℓ m k k₀ R A c U hn hk hk0
  exact_mod_cast h
