-- Prove2me | solution 1 for RSListDecodingCapacity.AllRates.corollary_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:40:13.734333+00:00
-- url     : https://prove2.me/submissions/72a16105-9d4e-4306-9c69-44f354a4411d

import Definitions.hex_09.hex_79.Def_RSLDCap8

namespace RSLDAlg
open Polynomial RSListDecoding RSListDecodingCapacity.AllRates

theorem rat_eq_toNat_div (r : ℚ) (hr : 0 < r) : (r : ℝ) = (r.num.toNat : ℝ) / (r.den : ℝ) := by
  have h1 : (0 : ℤ) ≤ r.num := (Rat.num_pos.mpr hr).le
  have h2 : ((r.num.toNat : ℤ) : ℝ) = (r.num : ℝ) := by rw [Int.toNat_of_nonneg h1]
  rw [Rat.cast_def]
  push_cast at h2 ⊢
  rw [h2]

theorem Kof_eq (P : Params) (ε θ : ℚ) (hε : 0 < ε) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hen : P.en = ε.num.toNat) (hed : P.ed = ε.den) (htn : P.tn = θ.num.toNat) (htd : P.td = θ.den)
    (n : ℕ) : Kof P n = ambientDimension ε θ n := by
  have hθR : (θ : ℝ) = (P.tn : ℝ) / P.td := by rw [htn, htd]; exact rat_eq_toNat_div θ hθ
  have hεR : (ε : ℝ) = (P.en : ℝ) / P.ed := by rw [hen, hed]; exact rat_eq_toNat_div ε hε
  have htdpos : (0 : ℝ) < P.td := by rw [htd]; exact_mod_cast θ.den_pos
  have hedpos : (0 : ℝ) < P.ed := by rw [hed]; exact_mod_cast ε.den_pos
  have hle : P.tn ≤ P.td := by
    have : (θ : ℝ) < 1 := by exact_mod_cast hθ1
    rw [hθR, div_lt_one htdpos] at this
    exact_mod_cast this.le
  unfold Kof ambientDimension
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  congr 1
  rw [hθR, hεR]
  push_cast [hle]
  field_simp

theorem Aof_eq (P : Params) (ε : ℚ) (hε : 0 < ε)
    (hen : P.en = ε.num.toNat) (hed : P.ed = ε.den) (n : ℕ) :
    Aof P n = agreementThreshold ε n := by
  have hεR : (ε : ℝ) = (P.en : ℝ) / P.ed := by rw [hen, hed]; exact rat_eq_toNat_div ε hε
  have hedpos : 0 < P.ed := by rw [hed]; exact ε.den_pos
  unfold Aof agreementThreshold
  rw [hεR, show (P.en : ℝ) / P.ed * n = ((P.en * n : ℕ) : ℝ) / P.ed by push_cast; ring,
    ceil_div_nat _ _ hedpos]

theorem Bof_eq (P : Params) (ε θ : ℝ) (n : ℕ) (hA : Aof P n = agreementThreshold ε n)
    (hK : Kof P n = ambientDimension ε θ n) (hK2 : 2 ≤ Kof P n) :
    Bof P n = interpolationDegreeBudgetAt P.d ε θ n := by
  unfold Bof interpolationDegreeBudgetAt
  rw [← hA, ← hK, ceil_div_nat _ _ (by omega)]
  rfl

set_option maxHeartbeats 2000000 in
theorem main_thm :
    ∀ R δ : ℝ, 0 < R → R < 1 → 0 < δ → δ < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ M : Turing.TM2ComputableAux Bool Bool, ∃ Dt Dl : ℕ,
        ∀ n k : ℕ, 1 ≤ k → k ≤ n → (k : ℝ) / n ≤ R →
        ∀ q : ℕ, q.Prime → C * n ≤ (q : ℝ) →
        ∀ α : Fin n → ZMod q, Function.Injective α → ∀ y : Fin n → ZMod q,
          ∃ L : List (ZMod q)[X], L.Nodup ∧
            (∀ P : (ZMod q)[X], P ∈ L ↔ P ∈ listDecodingSet k α y ((R + δ) * n)) ∧
            HMBinPacking.OutputsWithin M (encDecodingInput k ⌈(R + δ) * n⌉₊ α y)
              (encPolyList k L) (q ^ Dt) ∧
            L.length ≤ q ^ Dl := by
  intro R δ hR hR1 hδ hδ1
  obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn (show R < min (R + δ) 1 from lt_min (by linarith) hR1)
  have hεpos' : (0 : ℝ) < ε := hR.trans hε1
  have hεpos : (0 : ℚ) < ε := by exact_mod_cast hεpos'
  have hεlt1 : (ε : ℝ) < 1 := lt_of_lt_of_le hε2 (min_le_right _ _)
  have hεRδ : (ε : ℝ) ≤ R + δ := (lt_of_lt_of_le hε2 (min_le_left _ _)).le
  have hRε : 0 < 1 - R / ε := by rw [sub_pos, div_lt_one hεpos']; exact hε1
  obtain ⟨θ, hθ1, hθ2⟩ := exists_rat_btwn hRε
  have hθpos' : (0 : ℝ) < θ := hθ1
  have hθpos : (0 : ℚ) < θ := by exact_mod_cast hθpos'
  have hθlt1' : (θ : ℝ) < 1 := by have : 0 < R / ε := div_pos hR hεpos'; linarith
  have hθlt1 : θ < 1 := by exact_mod_cast hθlt1'
  have hRle : R ≤ (1 - θ) * ε := by
    have h : R / ε ≤ 1 - θ := by linarith
    rwa [div_le_iff₀ hεpos'] at h
  obtain ⟨d, hd2, hcap⟩ := interp_capstone hεpos' hθpos' hθlt1'
  obtain ⟨P, hPd, hPen, hPed, hPtn, hPtd, hPn0, hPW, hPC⟩ : ∃ P : Params, P.d = d ∧
      P.en = ε.num.toNat ∧ P.ed = ε.den ∧ P.tn = θ.num.toNat ∧ P.td = θ.den ∧
      P.n0 = (d + 1) * θ.den * ε.den ∧ P.W = interpolationWeightBudgetAt θ d ∧
      P.Cc = higherJetDegreeBudgetAt θ d :=
    ⟨⟨d, ε.num.toNat, ε.den, θ.num.toNat, θ.den, (d + 1) * θ.den * ε.den,
      interpolationWeightBudgetAt θ d, higherJetDegreeBudgetAt θ d⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  subst hPd
  have hKeq : ∀ n, Kof P n = ambientDimension ε θ n := fun n =>
    Kof_eq P ε θ hεpos hθpos hθlt1 hPen hPed hPtn hPtd n
  have hAeq : ∀ n, Aof P n = agreementThreshold ε n := fun n => Aof_eq P ε hεpos hPen hPed n
  obtain ⟨C0, M, hM⟩ := FptBridge.fpt_of_poly
    (α := Σ p : ℕ × ℕ × ℕ, (Fin p.1 → ZMod p.2.2) × (Fin p.1 → ZMod p.2.2))
    (fun a => encDecodingInput a.1.2.1 ⌈(R + δ) * a.1.1⌉₊ a.2.1 a.2.2)
    (fun a => Nat.size a.1.2.2)
    (fun a => decode P (encDecodingInput a.1.2.1 ⌈(R + δ) * a.1.1⌉₊ a.2.1 a.2.2,
      List.replicate (2 ^ Nat.size a.1.2.2) ()))
    kf poly_kf (fun a => kf_input _ _ _ _) (decode P) (poly_decode P) (fun a => rfl)
  refine ⟨((P.d ^ 3 + P.d + 2 : ℕ) : ℝ), by positivity, M, 11 * C0, max P.n0 (2 * P.d + 5), ?_⟩
  intro n k hk1 hkn hkR q hq hCq α hα y
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hCqN : (P.d ^ 3 + P.d + 2) * n ≤ q := by exact_mod_cast hCq
  have hnq : n ≤ q := le_trans (Nat.le_mul_of_pos_left n (by positivity)) hCqN
  set pad : List Unit := List.replicate (2 ^ Nat.size q) () with hpad
  have hpadlen : pad.length = 2 ^ Nat.size q := by simp [pad]
  have hqpad : q < pad.length := by rw [hpadlen]; exact Nat.lt_size_self q
  set A := ⌈(R + δ) * n⌉₊ with hA

  have hcands : ∃ cands : List (List ℕ),
      cands = (if n < P.n0 then candSmall pad q k P.n0
        else candLarge P pad q n (resList α) (resList y)) ∧
      (∀ cv ∈ cands, ∀ a ∈ cv, a < q) ∧
      (∀ Pp : (ZMod q)[X], Pp.degree < k → A ≤ agreement α y Pp → ∃ cv ∈ cands, polyOf q cv = Pp) ∧
      cands.length ≤ q ^ max P.n0 (2 * P.d + 5) := by
    refine ⟨_, rfl, ?_⟩
    by_cases hsmall : n < P.n0
    · rw [if_pos hsmall]
      obtain ⟨h1, h2, h3⟩ := candSmall_complete (q := q) (k := k) (n0 := P.n0) pad hqpad.le
        (by omega)
      exact ⟨h1, fun Pp hdeg _ => h2 Pp hdeg,
        h3.trans (Nat.pow_le_pow_right hq.pos (le_max_left _ _))⟩
    · rw [if_neg hsmall]
      have hn0 : (P.d + 1) * θ.den * ε.den ≤ n := by rw [← hPn0]; omega
      have hKd : P.d + 1 ≤ Kof P n := by
        unfold Kof
        rw [hPtn, hPtd, hPen, hPed, Nat.le_div_iff_mul_le (by positivity)]
        have h1 : 1 ≤ θ.den - θ.num.toNat := by
          have h' : (θ : ℝ) = (θ.num.toNat : ℝ) / θ.den := rat_eq_toNat_div θ hθpos
          have hd : (0 : ℝ) < θ.den := by exact_mod_cast θ.den_pos
          have h'' := hθlt1'
          rw [h', div_lt_one hd] at h''
          have : θ.num.toNat < θ.den := by exact_mod_cast h''
          omega
        have h2 : 1 ≤ ε.num.toNat := by
          have := Rat.num_pos.mpr hεpos
          omega
        calc (P.d + 1) * (θ.den * ε.den) = (P.d + 1) * θ.den * ε.den := by ring
          _ ≤ n := hn0
          _ = 1 * 1 * n := by ring
          _ ≤ (θ.den - θ.num.toNat) * ε.num.toNat * n := by gcongr
      have hK2 : 2 ≤ Kof P n := by omega
      have hKle : Kof P n ≤ n := by
        rw [hKeq]; unfold ambientDimension
        apply Nat.floor_le_of_le
        have : (1 - (θ : ℝ)) * ε ≤ 1 := by nlinarith
        nlinarith
      have hAle : Aof P n ≤ n := by
        rw [hAeq]; unfold agreementThreshold
        rw [Nat.ceil_le]; nlinarith
      have hA1 : 1 ≤ Aof P n := by
        rw [hAeq]; unfold agreementThreshold
        exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
      have hmAq : mOf P * Aof P n < q := by
        show P.d ^ 3 * Aof P n < q
        calc P.d ^ 3 * Aof P n ≤ P.d ^ 3 * n := Nat.mul_le_mul_left _ hAle
          _ < (P.d ^ 3 + P.d + 2) * n := by nlinarith
          _ ≤ q := hCqN
      have hKq : Kof P n + P.d + 1 ≤ q := by
        calc Kof P n + P.d + 1 ≤ n + (P.d + 1) * 1 := by omega
          _ ≤ n + (P.d + 1) * n := by gcongr
          _ = (P.d + 2) * n := by ring
          _ ≤ (P.d ^ 3 + P.d + 2) * n := Nat.mul_le_mul_right _ (by omega)
          _ ≤ q := hCqN
      have hdK : P.d < ambientDimension ε θ n := by rw [← hKeq]; omega
      have hex : ∃ Q : DifferentialPolynomial q P.d, Q ≠ 0 ∧
          Q ∈ interpolationSpace q P.d (mOf P) (Aof P n) (Kof P n) (Bof P n) P.W P.Cc ∧
          ∀ i : Fin n, SatisfiesLocalConstraints (mOf P) (α i) (y i) Q := by
        obtain ⟨Q, hQ1, hQ2, hQ3⟩ := hcap P.d le_rfl n (by omega) hdK q hq α y
        refine ⟨Q, hQ1, ?_, fun i => by unfold mOf; exact hQ3 i⟩
        rw [hPW, hPC, hAeq, hKeq, Bof_eq P ε θ n (hAeq n) (hKeq n) hK2]
        unfold mOf
        exact hQ2
      obtain ⟨h1, h2, h3⟩ := candLarge_complete P pad (by omega) hK2 hA1 hmAq hKq
        hqpad α y hα hex
      refine ⟨h1, fun Pp hdeg hagr => h2 Pp ?_ ?_,
        h3.trans (Nat.pow_le_pow_right hq.pos (le_max_right _ _))⟩
      · have hkK : k ≤ Kof P n := by
          rw [hKeq]; unfold ambientDimension
          apply Nat.le_floor
          rw [div_le_iff₀ hnR] at hkR
          exact hkR.trans (mul_le_mul_of_nonneg_right hRle hnR.le)
        exact lt_of_lt_of_le hdeg (by exact_mod_cast hkK)
      · refine le_trans ?_ hagr
        rw [hAeq]; unfold agreementThreshold
        exact Nat.ceil_mono (by nlinarith)
  obtain ⟨cands, hcdef, hc, hcomp, hclen⟩ := hcands
  obtain ⟨h1, h2, h3, h4⟩ := prune_exact (A := A) pad (by omega) α y cands hc hcomp
  set L0 := dedupL ((cands.filter (keep q k A (resList α) (resList y))).map (fixLen pad k))
  refine ⟨L0.map (polyOf q), h2, ?_, ?_, ?_⟩
  · intro Pp
    rw [h3 Pp]
    simp only [listDecodingSet, Set.mem_setOf_eq]
    rw [hA, Nat.ceil_le]
  · have hout := hM ⟨(n, k, q), (α, y)⟩
    simp only at hout
    rw [decode_eq, ← hcdef, encOut_eq L0 h1] at hout
    refine outputsWithin_mono hout (time_bound C0 q _ hq2 ?_)
    clear hout hM hcap
    have hlen := encDecodingInput_length (q := q) k A α y
    generalize (encDecodingInput k A α y).length = len at hlen ⊢
    have hA2 : A ≤ 2 * n := by
      rw [hA, Nat.ceil_le]; push_cast
      exact mul_le_mul_of_nonneg_right (by linarith only [hR1, hδ1]) hnR.le
    have hq6 : 64 ≤ q ^ 6 := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ q ^ 6 := Nat.pow_le_pow_left hq2 6
    have hqn : q * n ≤ q * q := Nat.mul_le_mul_left q hnq
    have hqq : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq2
    have hl1 : len + 1 ≤ 64 * (q * q) := by
      have : 4 * q * n = 4 * (q * n) := by ring
      omega
    calc len + 1 ≤ 64 * (q * q) := hl1
      _ ≤ q ^ 6 * (q * q) := Nat.mul_le_mul_right _ hq6
      _ = q ^ 8 := by ring
  · rw [List.length_map]; exact h4.trans hclen

end RSLDAlg

open Polynomial RSListDecodingCapacity.AllRates

theorem solution :
    ∀ R δ : ℝ, 0 < R → R < 1 → 0 < δ → δ < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ M : Turing.TM2ComputableAux Bool Bool, ∃ Dt Dl : ℕ,
        ∀ n k : ℕ, 1 ≤ k → k ≤ n → (k : ℝ) / n ≤ R →
        ∀ q : ℕ, q.Prime → C * n ≤ (q : ℝ) →
        ∀ α : Fin n → ZMod q, Function.Injective α → ∀ y : Fin n → ZMod q,
          ∃ L : List (ZMod q)[X], L.Nodup ∧
            (∀ P : (ZMod q)[X], P ∈ L ↔ P ∈ listDecodingSet k α y ((R + δ) * n)) ∧
            HMBinPacking.OutputsWithin M (encDecodingInput k ⌈(R + δ) * n⌉₊ α y)
              (encPolyList k L) (q ^ Dt) ∧
            L.length ≤ q ^ Dl :=
  RSLDAlg.main_thm
