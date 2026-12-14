-- Prove2me | solution 1 for CatalyticNC2.nc2_in_almost_catalytic_logspace
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:08:59.845382+00:00
-- url     : https://prove2.me/submissions/40fd3ae6-bc99-468b-ad89-5cddb9dba304
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Theorems.hex_fd.hex_f7.Thm_CatalyticNC2_wide_compile
import Theorems.hex_f6.hex_fe.Thm_CatalyticNC2_l1_width_nc2
import Theorems.hex_de.hex_22.Thm_CatalyticNC2_l1_program_nc2
open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolAlmost

theorem encode_length_ge (I : Instance) (h : I.Valid) : 5 ≤ I.encode.length := by
  obtain ⟨ho, _⟩ := h
  simp only [Instance.encode, unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem logBudget_le (n : ℕ) (hn : 5 ≤ n) : logBudget n ≤ 2 * Nat.log 2 n := by
  unfold logBudget
  have h1 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n * 2) := Nat.log_mono_right (by omega)
  have h2 : Nat.log 2 (n * 2) = Nat.log 2 n + 1 := Nat.log_mul_base (by norm_num) (by omega)
  have h3 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

theorem logBudget_succ_le (n : ℕ) (hn : 5 ≤ n) : logBudget n + 1 ≤ n ^ 2 := by
  unfold logBudget
  have h1 : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
  nlinarith

theorem loglog_pos (n : ℕ) (hn : 5 ≤ n) : 1 ≤ Nat.log 2 (Nat.log 2 n) := by
  have h3 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  exact Nat.le_log_of_pow_le (by norm_num) (by omega)

theorem loglog_le (n : ℕ) (hn : 5 ≤ n) : Nat.log 2 (Nat.log 2 n) ≤ n := by
  have h1 : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
  have h2 : Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.log_le_self 2 _
  omega

theorem sum_le (n W t tw : ℕ) (hn : 5 ≤ n) (hW : 1 ≤ W) (ht : t ≤ W) (htw : tw ≤ W) :
    t + tw + n + 2 ≤ W * n ^ 2 := by
  have h1 : n + 4 ≤ n ^ 2 := by nlinarith
  have h2 : n ≤ W * n := Nat.le_mul_of_pos_left _ hW
  calc t + tw + n + 2 ≤ W * (n + 4) := by rw [Nat.mul_add]; omega
    _ ≤ W * n ^ 2 := Nat.mul_le_mul_left _ h1

theorem time_le (n A k₁ k₂ lam ω t tw t' : ℕ) (hn : 5 ≤ n) (hlam : 1 ≤ lam)
    (hlamn : lam ≤ n) (hω : ω = logBudget n * lam)
    (ht : t ≤ n ^ (k₂ * lam)) (htw : tw ≤ n ^ k₁)
    (ht' : t' ≤ A * (ω + 1) ^ 2 * (t + tw + n + 2)) :
    t' ≤ n ^ ((A + k₁ + k₂ + 8) * lam) := by
  have hA : A ≤ n ^ A := by
    have h1 : A < 2 ^ A := Nat.lt_two_pow_self
    have h2 : 2 ^ A ≤ n ^ A := Nat.pow_le_pow_left (by omega) A
    omega
  have hlb := logBudget_succ_le n hn
  have hω1 : ω + 1 ≤ n ^ 2 * n := by
    calc ω + 1 ≤ (logBudget n + 1) * lam := by subst hω; rw [Nat.add_mul]; omega
      _ ≤ n ^ 2 * n := Nat.mul_le_mul hlb hlamn
  have hX : 0 < n ^ k₁ := Nat.pow_pos (by omega)
  have hY : 0 < n ^ (k₂ * lam) := Nat.pow_pos (by omega)
  have h3 : t + tw + n + 2 ≤ n ^ k₁ * n ^ (k₂ * lam) * n ^ 2 :=
    sum_le n _ t tw hn (Nat.mul_pos hX hY)
      (le_trans ht (Nat.le_mul_of_pos_left _ hX))
      (le_trans htw (Nat.le_mul_of_pos_right _ hY))
  have hexp : A + k₁ + k₂ * lam + 8 ≤ (A + k₁ + k₂ + 8) * lam := by
    have h4 : A + k₁ + 8 ≤ (A + k₁ + 8) * lam := Nat.le_mul_of_pos_right _ hlam
    have h5 : (A + k₁ + k₂ + 8) * lam = (A + k₁ + 8) * lam + k₂ * lam := by ring
    omega
  calc t' ≤ A * (ω + 1) ^ 2 * (t + tw + n + 2) := ht'
    _ ≤ n ^ A * (n ^ 2 * n) ^ 2 * (n ^ k₁ * n ^ (k₂ * lam) * n ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.pow_le_pow_left hω1 2)) h3
    _ = n ^ (A + k₁ + k₂ * lam + 8) := by ring
    _ ≤ n ^ ((A + k₁ + k₂ + 8) * lam) := Nat.pow_le_pow_right (by omega) hexp

theorem space_le (n B C lam ω : ℕ) (hn : 5 ≤ n) (hω : ω = logBudget n * lam)
    (hC : 2 * B ≤ C) : B * ω ≤ C * Nat.log 2 n * lam := by
  have h2 := logBudget_le n hn
  subst hω
  calc B * (logBudget n * lam) ≤ B * (2 * Nat.log 2 n * lam) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
    _ = 2 * B * (Nat.log 2 n * lam) := by ring
    _ ≤ C * (Nat.log 2 n * lam) := Nat.mul_le_mul_right _ hC
    _ = C * Nat.log 2 n * lam := by ring

end CatalyticNC2.SolAlmost

open CatalyticNC2.SolAlmost in
theorem solution (a : ℕ) :
    ∃ (M : CatalyticMatching.General.Machine) (c : ℕ),
      ∀ I : Instance, I.Valid →
        let n : ℕ := I.encode.length
        I.depthBound ≤ a * (Nat.log 2 n) ^ 2 →
        ∀ τ : List Bool, τ.length = n ^ c →
          Evaluates M I.encode τ [I.value]
            (c * Nat.log 2 n * Nat.log 2 (Nat.log 2 n))
            (n ^ (c * Nat.log 2 (Nat.log 2 n))) := by
  obtain ⟨R₁, c₁, k₁, Wd, ρ, hR₁, hc₁, hW⟩ := l1_width_nc2
  obtain ⟨R₂, c₂, e, k₂, P, hR₂, hc₂, hP⟩ := l1_program_nc2 a
  obtain ⟨M, A, B, hM⟩ := wide_compile R₁ c₁ R₂ c₂ hR₁ hc₁ hR₂ hc₂ Wd ρ P
  refine ⟨M, e + A + k₁ + k₂ + 2 * B + 10, ?_⟩
  intro I hI
  dsimp only
  intro hdepth τ hτ
  have hn : 5 ≤ I.encode.length := encode_length_ge I hI
  have hlam := loglog_pos I.encode.length hn
  have hlamn := loglog_le I.encode.length hn
  obtain ⟨sw, tw, hEw, hcatw, houtw, hω, htw⟩ := hW I hI τ
  have hτ' : I.encode.length ^ e ≤ τ.length := by
    rw [hτ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨s', t, hE, hcat, hout, ht⟩ := hP I hI hdepth τ hτ'
  rw [← hω] at hE
  have hlb : logBudget I.encode.length ≤ sw.reg ρ := by
    rw [hω]; exact Nat.le_mul_of_pos_right _ hlam
  obtain ⟨t', ht', ⟨cfg, hrun, hst, hcc, hco⟩, hwb⟩ :=
    hM I.encode τ sw tw s' t hEw hcatw houtw hlb hE
  refine ⟨t', ?_, cfg, hrun, hst, by rw [hcc, hcat], by rw [hco, hout], ?_⟩
  · have h1 := time_le _ A k₁ k₂ _ _ t tw t' hn hlam hlamn hω ht htw ht'
    exact le_trans h1 (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (by omega)))
  · intro s hs cf hcf
    have h1 := hwb s hs cf hcf
    have h2 := space_le I.encode.length B (e + A + k₁ + k₂ + 2 * B + 10) _ _ hn hω
      (by omega)
    omega
