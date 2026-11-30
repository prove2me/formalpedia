-- Prove2me | solution 1 for CEPolytopeHard.Red.core_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:08:19.499966+00:00
-- url     : https://prove2.me/submissions/0a3a095b-d0eb-4234-bb67-b8bf1f1b9ce0

import Mathlib
import Definitions.hex_4b.hex_94.Def_CEPolytopeHard_Red
import Definitions.hex_b6.hex_18.Def_CEPolytopeHard_MLGame_encode
import Definitions.hex_7b.hex_f1.Def_CEPolytopeHard_encodeDist
import Definitions.hex_4b.hex_ee.Def_CEPolytopeHard_MLGame_Valid
import Theorems.hex_51.hex_db.Thm_CEPolytopeHard_Red_build_correct
import Theorems.hex_f5.hex_52.Thm_CEPolytopeHard_Red_ce_fixed_set
import Theorems.hex_3f.hex_f7.Thm_CEPolytopeHard_Red_claim_4_2_fs
import Theorems.hex_1d.hex_0d.Thm_CEPolytopeHard_Red_decode_correct
import Theorems.hex_ab.hex_0a.Thm_CEPolytopeHard_eq_14
import Theorems.hex_5b.hex_6c.Thm_CEPolytopeHard_eq_18
import Theorems.hex_0d.hex_ff.Thm_CEPolytopeHard_polynomial_map
import Theorems.hex_28.hex_79.Thm_CEPolytopeHard_Red_poly_inst
import Theorems.hex_88.hex_7c.Thm_CEPolytopeHard_Red_poly_dec
import Theorems.hex_b8.hex_4f.Thm_CEPolytopeHard_Red_polyTime_length
import Theorems.hex_89.hex_f3.Thm_CEPolytopeHard_pcp_decoding
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_4b.hex_62.Def_CEPolytopeHard_ceProblem
set_option autoImplicit false
namespace CEPolytopeHard.Red.JCore
open CorrelatedAuctionComplexity.Main
theorem bitsNat_natBits (n : ℕ) : bitsNat (natBits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [natBits, bitsNat]
    · have hd : Nat.digits 2 n = n % 2 :: Nat.digits 2 (n / 2) := Nat.digits_def' (by norm_num) hn
      have ih' := ih (n / 2) (Nat.div_lt_self hn (by norm_num))
      unfold natBits at ih' ⊢
      rw [hd]
      simp only [List.map_cons, bitsNat, List.foldr_cons] at ih' ⊢
      rw [ih']
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega
theorem prefixLength_rep (m : ℕ) (t : Bits) :
    prefixLength (List.replicate m true ++ false :: t) = some (m, t) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, prefixLength, ih]
theorem readNat_encodeNat (n : ℕ) (rest : Bits) :
    readNat (encodeNat n ++ rest) = some (n, rest) := by
  unfold readNat encodeNat
  rw [List.append_assoc, List.cons_append, prefixLength_rep]
  simp [bitsNat_natBits]
theorem encodeNat_ne_nil (n : ℕ) : encodeNat n ≠ [] := by
  unfold encodeNat; simp
theorem encodeNat_pu (n n' : ℕ) (r r' : Bits) (h : encodeNat n ++ r = encodeNat n' ++ r') :
    n = n' ∧ r = r' := by
  have h1 := readNat_encodeNat n r
  rw [h, readNat_encodeNat] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩
theorem pack_pu : ∀ (a b : List ℕ), pack a = pack b → a = b
  | [], [], _ => rfl
  | [], n :: b, h => by
    simp [pack, encodeNat_ne_nil] at h
  | n :: a, [], h => by
    simp [pack, encodeNat_ne_nil] at h
  | n :: a, n' :: b, h => by
    simp only [pack, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := encodeNat_pu n n' _ _ h
    rw [h1, pack_pu a b h2]
theorem length_le_pack (ns : List ℕ) : ns.length ≤ (pack ns).length := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have h1 : 1 ≤ (encodeNat n).length := List.length_pos_iff.mpr (encodeNat_ne_nil n)
    simp only [pack, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega
def PU {α : Type} (enc : α → List ℕ) : Prop :=
  ∀ x y : α, ∀ r r' : List ℕ, enc x ++ r = enc y ++ r' → x = y ∧ r = r'
theorem pu_flat {α : Type} (enc : α → List ℕ) (h : PU enc) :
    ∀ (l l' : List α), l.length = l'.length → ∀ r r' : List ℕ,
      l.flatMap enc ++ r = l'.flatMap enc ++ r' → l = l' ∧ r = r'
  | [], [], _, r, r', hh => by simpa using hh
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | x :: l, y :: l', hl, r, r', hh => by
    simp only [List.flatMap_cons, List.append_assoc] at hh
    obtain ⟨rfl, h2⟩ := h x y _ _ hh
    obtain ⟨rfl, rfl⟩ := pu_flat enc h l l' (by simpa using hl) r r' h2
    exact ⟨rfl, rfl⟩
theorem pu_lenList {α : Type} (enc : α → List ℕ) (h : PU enc) : PU (lenList enc) := by
  intro l l' r r' hh
  simp only [lenList, List.cons_append, List.cons.injEq] at hh
  exact pu_flat enc h l l' hh.1 r r' hh.2
theorem pu_pair {α β : Type} (e1 : α → List ℕ) (e2 : β → List ℕ) (h1 : PU e1) (h2 : PU e2) :
    PU (fun x : α × β => e1 x.1 ++ e2 x.2) := by
  intro x y r r' hh
  simp only [List.append_assoc] at hh
  obtain ⟨ha, hb⟩ := h1 _ _ _ _ hh
  obtain ⟨hc, hd⟩ := h2 _ _ _ _ hb
  exact ⟨Prod.ext ha hc, hd⟩
theorem intCode_inj (a b : ℤ) (h : intCode a = intCode b) : a = b := by
  unfold intCode at h
  split_ifs at h <;> omega
theorem pu_ratCode : PU ratCode := by
  intro x y r r' hh
  simp only [ratCode, List.cons_append, List.nil_append, List.cons.injEq] at hh
  obtain ⟨h1, h2, h3⟩ := hh
  have hn := intCode_inj _ _ h1
  have hd : x.den = y.den := by have := x.den_pos; have := y.den_pos; omega
  exact ⟨Rat.ext hn hd, h3⟩
theorem pu_nat2 : PU (fun v : ℕ × ℕ => [v.1, v.2]) := by
  intro x y r r' hh
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hh
  exact ⟨Prod.ext hh.1 hh.2.1, hh.2.2⟩
theorem pu_encRow : PU encRow := by
  have := pu_pair _ _ (pu_lenList _ pu_ratCode) pu_ratCode
  intro x y r r' hh
  exact this x y r r' hh
theorem pu_encMono : PU encMono := by
  have := pu_pair _ _ pu_ratCode (pu_lenList _ pu_nat2)
  intro x y r r' hh
  exact this x y r r' hh
theorem pu_encPlayer : PU encPlayer := by
  intro x y r r' hh
  simp only [encPlayer, List.cons_append, List.cons.injEq, List.append_assoc] at hh
  obtain ⟨h0, hh⟩ := hh
  obtain ⟨h1, hh⟩ := pu_lenList _ pu_encRow _ _ _ _ hh
  obtain ⟨h2, hh⟩ := pu_lenList _ pu_encMono _ _ _ _ hh
  cases x; cases y
  simp_all
theorem encode_inj (G G' : MLGame) (h : G'.encode = G.encode) : G' = G := by
  unfold MLGame.encode at h
  have h1 := pack_pu _ _ h
  have h2 := (pu_lenList _ pu_encPlayer G'.players G.players [] [] (by simpa using h1)).1
  cases G; cases G'; simp_all
theorem len_le_encode (G : MLGame) : (lenList encPlayer G.players).length ≤ G.encode.length :=
  length_le_pack _
theorem circuit_d_le (C : GCircuit) : C.d + 1 ≤ C.encode.length := by
  have h := length_le_pack (lenList encGate C.gates)
  have hs : ∀ l : List GGate, l.length ≤ (l.map fun g => (encGate g).length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih =>
      have : 1 ≤ (encGate g).length := by cases g <;> simp [encGate, ratCode]
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hlen : C.gates.length + 1 ≤ (lenList encGate C.gates).length := by
    simp only [lenList, List.length_cons, List.length_flatMap]
    have := hs C.gates
    omega
  show C.gates.length + 1 ≤ (pack (lenList encGate C.gates)).length
  omega
theorem prefix_take (a : ℕ) (s : Bits) :
    ((List.replicate a true ++ false :: s).takeWhile id).length = a := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, List.takeWhile_cons, ih]
theorem prefix_drop (a : ℕ) (s : Bits) :
    (List.replicate a true ++ false :: s).drop (a + 1) = s := by
  induction a with
  | zero => simp
  | succ a ih => simpa [List.replicate_succ] using ih
theorem instMap_prefix (τ δc : ℚ) (e : ℕ) (h : ℕ → ℕ) (s : Bits) :
    instMapCore τ δc e (prefixBy h s) =
      (gameOf τ δc e (h s.length) s.length (parseGates ((unpack s).getD []))).encode := by
  simp only [instMapCore, prefixBy, prefix_take, prefix_drop]
end CEPolytopeHard.Red.JCore
set_option autoImplicit false
namespace CEPolytopeHard.Red.JCore
theorem pow_bound (K : ℕ) : (2 * K + 6) * (K + 1) ≤ 2 ^ (2 * K + 3) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    have h : 2 ^ (2 * (K + 1) + 3) = 4 * 2 ^ (2 * K + 3) := by
      rw [show 2 * (K + 1) + 3 = (2 * K + 3) + 2 by ring, pow_add]; ring
    rw [h]; nlinarith
theorem self_le_two_pow (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le
theorem B_bound (K0 : ℕ) : (2 * K0 + 3 + 3) * K0 ≤ 2 ^ (2 * K0 + 3) := by
  have := pow_bound K0
  nlinarith
theorem pk_le (w k : ℕ) (hw : 1 ≤ w) : w ^ k + k ≤ (k + 1) * w ^ k := by
  have : 1 ≤ w ^ k := Nat.one_le_pow _ _ hw
  nlinarith
theorem size_exp (kI Cn n : ℕ) (hn : 1 ≤ n) :
    ((2 ^ (2 * (kI * Cn) + 3) * n + 1 + n) ^ kI + kI) ^ Cn ≤ 2 ^ (2 ^ (2 * (kI * Cn) + 3) * n) := by
  set K0 := kI * Cn with hK0
  set B := 2 * K0 + 3 with hB
  set A := 2 ^ B with hA
  have hA2 : 2 ≤ A := by
    rw [hA]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw1 : A * n + 1 + n ≤ (A + 2) * n := by nlinarith
  have h1 : (A * n + 1 + n) ^ kI + kI ≤ (kI + 1) * ((A + 2) * n) ^ kI :=
    le_trans (pk_le _ _ (by omega)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw1 _))
  have h2 : kI + 1 ≤ 2 ^ kI := Nat.lt_two_pow_self
  have h3 : A + 2 ≤ 2 ^ (B + 1) := by rw [pow_succ]; omega
  have h4 : n ≤ 2 ^ n := self_le_two_pow n
  have h5 : (kI + 1) * ((A + 2) * n) ^ kI ≤ 2 ^ kI * (2 ^ (B + 1) * 2 ^ n) ^ kI :=
    Nat.mul_le_mul h2 (Nat.pow_le_pow_left (Nat.mul_le_mul h3 h4) _)
  have h6 : 2 ^ kI * (2 ^ (B + 1) * 2 ^ n) ^ kI = 2 ^ (kI + (B + 1 + n) * kI) := by
    rw [← pow_add, ← pow_mul, ← pow_add]
  have h7 : ((A * n + 1 + n) ^ kI + kI) ^ Cn ≤ 2 ^ ((kI + (B + 1 + n) * kI) * Cn) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (le_trans h1 (h6 ▸ h5)) _
  refine le_trans h7 (Nat.pow_le_pow_right (by norm_num) ?_)
  have hb := B_bound K0
  rw [← hB] at hb
  have : (kI + (B + 1 + n) * kI) * Cn = (B + 2) * K0 + n * K0 := by rw [hK0]; ring
  rw [this]
  have hAB : (B + 3) * K0 ≤ A := by rw [hA]; simpa [hB] using hb
  calc (B + 2) * K0 + n * K0 ≤ n * ((B + 2) * K0) + n * K0 := by
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hn) _
    _ = (B + 3) * K0 * n := by ring
    _ ≤ A * n := Nat.mul_le_mul_right n hAB
theorem clog_le_self (n : ℕ) : Nat.clog 2 (n + 1) ≤ n := by
  apply Nat.clog_le_of_le_pow
  exact Nat.lt_two_pow_self
theorem size_poly (kI Cn n : ℕ) :
    ((2 ^ (2 * (kI * Cn) + 3) * (Nat.clog 2 (n + 1) + 1) + 1 + n) ^ kI + kI) ^ Cn ≤
      2 ^ (2 ^ (2 * (kI * Cn) + 3) * (Nat.clog 2 (n + 1) + 1)) := by
  set K0 := kI * Cn with hK0
  set B := 2 * K0 + 3 with hB
  set A := 2 ^ B with hA
  set c := Nat.clog 2 (n + 1) with hc
  have hcn : c ≤ n := clog_le_self n
  have hA2 : 2 ≤ A := by
    rw [hA]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw1 : A * (c + 1) + 1 + n ≤ (A + 1) * (n + 1) := by nlinarith
  have h1 : (A * (c + 1) + 1 + n) ^ kI + kI ≤ (kI + 1) * ((A + 1) * (n + 1)) ^ kI :=
    le_trans (pk_le _ _ (by omega)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw1 _))
  have h2 : kI + 1 ≤ 2 ^ kI := Nat.lt_two_pow_self
  have h3 : A + 1 ≤ 2 ^ (B + 1) := by rw [pow_succ]; omega
  have h5 : (kI + 1) * ((A + 1) * (n + 1)) ^ kI ≤ 2 ^ kI * (2 ^ (B + 1)) ^ kI * (n + 1) ^ kI := by
    rw [mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 (Nat.pow_le_pow_left h3 _))
  have h6 : 2 ^ kI * (2 ^ (B + 1)) ^ kI = 2 ^ ((B + 2) * kI) := by
    rw [← pow_mul, ← pow_add]; ring_nf
  rw [h6] at h5
  have h7 : ((A * (c + 1) + 1 + n) ^ kI + kI) ^ Cn ≤ 2 ^ ((B + 2) * K0) * (n + 1) ^ K0 := by
    calc ((A * (c + 1) + 1 + n) ^ kI + kI) ^ Cn ≤ (2 ^ ((B + 2) * kI) * (n + 1) ^ kI) ^ Cn :=
          Nat.pow_le_pow_left (le_trans h1 h5) _
      _ = 2 ^ ((B + 2) * K0) * (n + 1) ^ K0 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, hK0]; ring_nf
  refine le_trans h7 ?_
  have hb := B_bound K0
  rw [← hB] at hb
  have hAB : (B + 3) * K0 ≤ A := by rw [hA]; simpa [hB] using hb
  have hK0A : K0 ≤ A := by nlinarith
  have hn2 : n + 1 ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) _
  have e1 : 2 ^ ((B + 2) * K0) ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have e2 : (n + 1) ^ K0 ≤ (2 ^ c) ^ A :=
    le_trans (Nat.pow_le_pow_right (by omega) hK0A) (Nat.pow_le_pow_left hn2 _)
  calc 2 ^ ((B + 2) * K0) * (n + 1) ^ K0 ≤ 2 ^ A * (2 ^ c) ^ A := Nat.mul_le_mul e1 e2
    _ = 2 ^ (A * (c + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
end CEPolytopeHard.Red.JCore
set_option autoImplicit false
namespace CEPolytopeHard.Red.JCore
open CorrelatedAuctionComplexity.Main
theorem d0_players (τ : ℚ) (p r m b M pad : ℕ) :
    ∀ P ∈ (buildGame τ p r 0 m b M pad []).players,
      P.dim = 0 ∧ (∀ row ∈ P.rows, row = ([], 1)) ∧ P.monos = [((1 : ℚ) / 3, [])] := by
  intro P hP
  simp only [buildGame, List.mem_cons, List.mem_map, List.mem_range] at hP
  rcases hP with rfl | rfl | ⟨j, _, rfl⟩
  · refine ⟨by simp, ?_, by simp [monosX]⟩
    intro row hrow
    simp [playerRows] at hrow
    simp [hrow.2]
  · refine ⟨by simp, ?_, by simp [monosY]⟩
    intro row hrow
    simp [playerRows] at hrow
  · refine ⟨by simp, ?_, by simp [monosCopy]⟩
    intro row hrow
    simp [playerRows] at hrow
theorem d0_valid (τ : ℚ) (p r m b M pad : ℕ) :
    (buildGame τ p r 0 m b M pad []).Valid ∧ (buildGame τ p r 0 m b M pad []).n = 2 * p + 3 := by
  set G := buildGame τ p r 0 m b M pad [] with hG
  have hpl : ∀ i : Fin G.n, (G.player i).dim = 0 ∧ (∀ row ∈ (G.player i).rows, row = ([], 1)) ∧
      (G.player i).monos = [((1 : ℚ) / 3, [])] := fun i =>
    d0_players τ p r m b M pad _ (List.get_mem _ _)
  refine ⟨⟨?_, ?_, ?_⟩, by simp [hG, buildGame, MLGame.n]⟩
  · intro i
    obtain ⟨h1, h2, h3⟩ := hpl i
    refine ⟨fun row hr => ?_, fun mo hm => ?_⟩
    · rw [h2 row hr]; simp [MLGame.dim, h1]
    · rw [h3] at hm; simp at hm; subst hm; simp
  · intro i
    obtain ⟨h1, h2, h3⟩ := hpl i
    have hd : G.dim i = 0 := h1
    have hsub : ∀ y : Fin (G.dim i) → ℝ, y ∈ G.strategySet i := by
      intro y row hr
      rw [h2 row hr]
      unfold MLGame.rowHolds
      have : ∀ c : Fin (G.dim i), False := fun c => by have := c.isLt; omega
      simp only [Finset.univ_eq_empty_iff.mpr ⟨this⟩, Finset.sum_empty]
      norm_num
    refine ⟨⟨0, hsub 0⟩, ?_⟩
    refine Metric.isBounded_iff.mpr ⟨0, fun y _ z _ => ?_⟩
    have : y = z := funext fun c => absurd c.isLt (by omega)
    rw [this, dist_self]
  · intro x _ i
    obtain ⟨h1, h2, h3⟩ := hpl i
    unfold MLGame.utility
    rw [h3]
    norm_num
end CEPolytopeHard.Red.JCore
set_option autoImplicit false
namespace CEPolytopeHard.Red.JCore
open CorrelatedAuctionComplexity.Main
theorem natCeil_cast (x : ℚ) : ⌈(x : ℝ)⌉₊ = ⌈x⌉₊ := by
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by exact_mod_cast Nat.le_ceil x)
  · exact Nat.ceil_le.mpr (by have := Nat.le_ceil (x : ℝ); exact_mod_cast this)
theorem lam_cast (τ : ℚ) : lam (τ : ℝ) = ((lamQ τ : ℚ) : ℝ) := by
  unfold lam lamQ; push_cast; rfl
theorem pOf_ge (τ : ℚ) : (4 * lam (τ : ℝ) / τ) ^ 2 ≤ ((pOf τ : ℕ) : ℝ) := by
  rw [lam_cast]
  have h := Nat.le_ceil ((4 * lamQ τ / τ) ^ 2)
  unfold pOf
  exact_mod_cast h
theorem lam_ge_one (τ : ℝ) : 1 ≤ lam τ := le_max_left _ _
theorem distOf_support (G : MLGame) (L : List (ℚ × List (List ℚ))) (x : G.Profile)
    (hx : x ∈ (G.distOf L).support) :
    ∃ i < L.length, x = G.ratProfile (L.getD i (0, [])).2 := by
  induction L with
  | nil => simp [MLGame.distOf] at hx
  | cons e L ih =>
    by_cases h : x = G.ratProfile e.2
    · exact ⟨0, by simp, by simpa using h⟩
    · have hx' : x ∈ (G.distOf L).support := by
        rw [Finsupp.mem_support_iff] at hx ⊢
        simp only [MLGame.distOf, List.map_cons, List.sum_cons, Finsupp.add_apply] at hx
        rw [Finsupp.single_apply, if_neg (Ne.symm h), zero_add] at hx
        exact hx
      obtain ⟨i, hi, hxi⟩ := ih hx'
      exact ⟨i + 1, by simp; omega, by simpa using hxi⟩
theorem buildGame_n (τ : ℚ) (p r d m b M pad : ℕ) (gates : List GGate) :
    (buildGame τ p r d m b M pad gates).n = 2 * p + 3 := by
  simp [buildGame, MLGame.n]
theorem buildGame_mem (τ : ℚ) (p r d m b M pad : ℕ) (gates : List GGate) :
    ∀ P ∈ (buildGame τ p r d m b M pad gates).players, P.dim = r * d * (m + 2) := by
  intro P hP
  simp only [buildGame, List.mem_cons, List.mem_map, List.mem_range] at hP
  rcases hP with rfl | rfl | ⟨j, _, rfl⟩ <;> rfl
theorem buildGame_dim (τ : ℚ) (p r d m b M pad : ℕ) (gates : List GGate)
    (i : Fin (buildGame τ p r d m b M pad gates).n) :
    (buildGame τ p r d m b M pad gates).dim i = r * d * (m + 2) :=
  buildGame_mem τ p r d m b M pad gates _ (List.get_mem _ _)
theorem coord_ratProfile (τ : ℚ) (p r d m b M pad : ℕ) (gates : List GGate)
    (pl : List (List ℚ)) (c : ℕ) (hc : c < r * d * (m + 2)) :
    (buildGame τ p r d m b M pad gates).coord
      ((buildGame τ p r d m b M pad gates).ratProfile pl) (0, c) = (((pl.getD 0 []).getD c 0 : ℚ) : ℝ) := by
  have hn : 0 < (buildGame τ p r d m b M pad gates).n := by rw [buildGame_n]; omega
  unfold MLGame.coord
  rw [dif_pos hn, dif_pos (by rw [buildGame_dim]; exact hc)]
  rfl
theorem m4_bound (ρq : ℚ) (hρq : 0 < ρq) (m : ℕ) (hm : m = mOf ρq) :
    (4 : ℝ) ^ (-((m : ℤ) + 1)) ≤ ((ρq : ℚ) : ℝ) ^ 2 / 4 := by
  have hρ : (0 : ℝ) < (ρq : ℝ) := by exact_mod_cast hρq
  have h4m : ((⌈1 / ρq ^ 2⌉₊ : ℕ) : ℝ) ≤ (4 : ℝ) ^ m := by
    have h := le_trans (Nat.le_pow_clog (by norm_num : 1 < 4) ⌈1 / ρq ^ 2⌉₊)
      (Nat.pow_le_pow_right (by norm_num : 0 < 4) (show Nat.clog 4 ⌈1 / ρq ^ 2⌉₊ ≤ m by
        rw [hm]; exact le_max_right _ _))
    exact_mod_cast h
  have h1 : 1 / (ρq : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
    refine le_trans ?_ h4m
    have := Nat.le_ceil (1 / ρq ^ 2)
    have h' : ((1 / ρq ^ 2 : ℚ) : ℝ) ≤ ((⌈1 / ρq ^ 2⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
    simpa using h'
  have hz : (4 : ℝ) ^ (-((m : ℤ) + 1)) = 1 / ((4 : ℝ) ^ m * 4) := by
    rw [zpow_neg, one_div, ← pow_succ]
    norm_cast
  rw [hz]
  have hpos : (0 : ℝ) < (4 : ℝ) ^ m * 4 := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num)]
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith
theorem lt_aux (l d j r m : ℕ) (hj : j < d) (hl : l < r) : l * d + j < r * d * (m + 2) := by
  have h1 : l * d + j < (l + 1) * d := by rw [add_mul, one_mul]; omega
  have h2 : (l + 1) * d ≤ r * d := Nat.mul_le_mul_right _ hl
  have h3 : r * d ≤ r * d * (m + 2) := Nat.le_mul_of_pos_right _ (by omega)
  omega
theorem le_aux (l d r m : ℕ) (hl : l < r) : (l + 1) * d ≤ r * d * (m + 2) := by
  have h2 : (l + 1) * d ≤ r * d := Nat.mul_le_mul_right _ hl
  have h3 : r * d ≤ r * d * (m + 2) := Nat.le_mul_of_pos_right _ (by omega)
  omega
theorem chain (τ γ δ : ℚ) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (a pad p r m b M : ℕ) (ha : 1 ≤ a)
    (C : GCircuit) (hwf : C.WellFormed) (hfo : C.FanOutTwo) (hd : 1 ≤ C.d)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : p = pOf τ) (hr : r = R0Of τ δ * (1 + a)) (hb : b = bOf τ δ)
    (hM : M = MOf (2 * p + 1) (zetaOf δ r b)) (hm : m = mOf (rho0Of (2 * p + 1) M (zetaOf δ r b)))
    (hgate : ∀ y ∈ Set.Icc (0 : Fin C.d → ℝ) 1,
      nnorm (circuitMap (τ : ℝ) p C y - y) ≤ (δ : ℝ) →
      (1 - (γ : ℝ)) * (C.d : ℝ) ≤ ({i : Fin C.d | GateSat (τ : ℝ) C y i}.ncard : ℝ))
    (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : 3 * ε ≤ (2 : ℝ) ^ (-⌈Real.logb 2 (4 / ((rho0Of (2 * p + 1) M (zetaOf δ r b) : ℚ) : ℝ) ^ 2)⌉))
    (L : List (ℚ × List (List ℚ)))
    (hshape : ∀ x ∈ L, (buildGame τ p r C.d m b M pad C.gates).Shaped x.2)
    (hce : IsApproxCE (buildGame τ p r C.d m b M pad C.gates).strategySet
      (buildGame τ p r C.d m b M pad C.gates).utility ε
      ((buildGame τ p r C.d m b M pad C.gates).distOf L))
    (hcard : ((buildGame τ p r C.d m b M pad C.gates).distOf L).support.card ≤ 2 ^ a) :
    (gcircuitProblem (τ : ℝ) (γ : ℝ)).answer C.encode
      (decodePair τ γ (2 * p + 3) (C.encode, encodeDist L)) := by
  have hτ0' : (0 : ℝ) < τ := by exact_mod_cast hτ0
  have hτ1' : (τ : ℝ) < 1 / 4 := by
    have : (τ : ℝ) < ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hτ1
    simpa using this
  have hδ0' : (0 : ℝ) < δ := by exact_mod_cast hδ0
  have hδ1' : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have hpge : (4 * lam (τ : ℝ) / τ) ^ 2 ≤ ((p : ℕ) : ℝ) := hp ▸ pOf_ge τ
  have hlamQ : 1 ≤ lamQ τ := le_max_left _ _
  have hR0 : 1 ≤ R0Of τ δ := by
    unfold R0Of
    apply Nat.one_le_iff_ne_zero.mpr
    apply Nat.pos_iff_ne_zero.mp
    apply Nat.ceil_pos.mpr
    unfold LQ; positivity
  have hr1 : 1 ≤ r := by rw [hr]; nlinarith
  have hb2 : 2 ≤ b := by
    rw [hb]; unfold bOf
    have h := Nat.le_ceil (max (max 2 (2 * lamQ τ + 1)) (2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3))
    have h2 : (2 : ℚ) ≤ max (max 2 (2 * lamQ τ + 1)) (2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast le_trans h2 h
  have hbb : 2 ^ 14 * (3 * lam (τ : ℝ) + 1) ^ 2 / (δ : ℝ) ^ 3 ≤ (b : ℝ) := by
    rw [hb]; unfold bOf
    have h := Nat.le_ceil (max (max 2 (2 * lamQ τ + 1)) (2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3))
    have h2 : 2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3 ≤ max (max 2 (2 * lamQ τ + 1)) (2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3) :=
      le_max_right _ _
    have h3 : ((2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3 : ℚ) : ℝ) ≤ ((⌈max (max 2 (2 * lamQ τ + 1)) (2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3)⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast le_trans h2 h
    rw [lam_cast]; unfold LQ at h3; push_cast at h3 ⊢; exact h3
  have hζq0 : 0 < zetaOf δ r b := by unfold zetaOf; positivity
  have hζ : ((zetaOf δ r b : ℚ) : ℝ) = (δ : ℝ) / (16 * r * (b : ℝ) ^ r) := by
    unfold zetaOf; push_cast; ring
  generalize hZ : zetaOf δ r b = ζq at hε hM hm hζq0 hζ
  have hζ0 : (0 : ℝ) < (ζq : ℝ) := by exact_mod_cast hζq0
  have hζ1 : ((ζq : ℚ) : ℝ) ≤ 1 := by
    rw [hζ, div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have h2 : (1 : ℝ) ≤ (b : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
    nlinarith
  have hM1 : 1 ≤ M := by
    rw [hM]; unfold MOf
    apply Nat.one_le_iff_ne_zero.mpr
    apply Nat.pos_iff_ne_zero.mp
    apply Nat.ceil_pos.mpr
    positivity
  have hMr : (M : ℝ) = (⌈64 * (3 * (((2 * p + 1 : ℕ) : ℝ)) + 1) ^ 2 / ((ζq : ℚ) : ℝ) ^ 2⌉₊ : ℕ) := by
    rw [hM]; unfold MOf
    rw [← natCeil_cast]; push_cast; rfl
  obtain ⟨_, _, _, htr⟩ := build_correct τ hτ0 hτ1 (p) hpge r m b M pad hr1 (by omega) hM1
    C hwf hfo hd
  obtain ⟨μ, hμ, hμc, hproj⟩ := htr ε _ hce
  have E14 := eq_14 C hwf hfo τ hτ0' hτ1' (p) hpge b (by omega) r
  have : Nonempty (Fin r × Fin C.d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hg : ∀ x ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1,
      liftG b (circuitMap (τ : ℝ) (p) C) x ∈ Set.Icc (0 : Fin r × Fin C.d → ℝ) 1 := by
    intro x hx
    rw [← E14.2.2.2.1 x hx]
    exact E14.2.2.1 _ (fun _ => hx)
  obtain ⟨k, P, π, X, hk, hP, hπ, hX, hXs, hbd⟩ :=
    ce_fixed_set (ι := Fin r × Fin C.d) m (2 * p + 1) (by omega) (M : ℝ)
      (by exact_mod_cast hM1) (liftG b (circuitMap (τ : ℝ) (p) C)) hg
      (gtilde (τ : ℝ) (p) C b) E14.2.2.1 E14.2.2.2.2 (3 * ε) μ hμ
  have hρq : 0 < rho0Of (2 * p + 1) M ζq := by
    unfold rho0Of
    have : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
    positivity
  have hρ₀ : ((rho0Of (2 * p + 1) M ζq : ℚ) : ℝ) =
      ((ζq : ℚ) : ℝ) / (32 * (((2 * p + 1 : ℕ) : ℝ) + 1) * (M : ℝ)) := by
    unfold rho0Of; push_cast; ring
  generalize hR : rho0Of (2 * p + 1) M ζq = ρq at hε hm hρq hρ₀
  have hm4 := m4_bound ρq hρq m hm
  generalize hES : (2 : ℝ) ^ (-⌈Real.logb 2 (4 / ((ρq : ℚ) : ℝ) ^ 2)⌉) = εs at hε
  have E18 := eq_18 (2 * p + 1) (by omega) (ζq : ℝ) hζ0 hζ1 (M : ℝ) (ρq : ℝ) εs
    (Real.sqrt (εs + (4 : ℝ) ^ (-((m : ℤ) + 1)))) hMr hρ₀ hES.symm m (by rw [hm]; exact lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) hm4 rfl
  have hfin := E18.2.2.2.2.2.2.2.2
  have hsq : Real.sqrt (3 * ε + (4 : ℝ) ^ (-((m : ℤ) + 1))) ≤
      Real.sqrt (εs + (4 : ℝ) ^ (-((m : ℤ) + 1))) := Real.sqrt_le_sqrt (by linarith)
  have hmono : 2 * (1 + ((2 * p + 1 : ℕ) : ℝ) * (M : ℝ)) * Real.sqrt (3 * ε + (4 : ℝ) ^ (-((m : ℤ) + 1))) +
      3 * ((2 * p + 1 : ℕ) : ℝ) * Real.sqrt ((M : ℝ)⁻¹ + (2 * ((2 * p + 1 : ℕ) : ℝ) + 1) *
        Real.sqrt (3 * ε + (4 : ℝ) ^ (-((m : ℤ) + 1)))) ≤
      2 * (1 + ((2 * p + 1 : ℕ) : ℝ) * (M : ℝ)) * Real.sqrt (εs + (4 : ℝ) ^ (-((m : ℤ) + 1))) +
      3 * ((2 * p + 1 : ℕ) : ℝ) * Real.sqrt ((M : ℝ)⁻¹ + (2 * ((2 * p + 1 : ℕ) : ℝ) + 1) *
        Real.sqrt (εs + (4 : ℝ) ^ (-((m : ℤ) + 1)))) := by
    gcongr
  have hfix : ∑ i, π i * nnorm (X i - ∑ j, P i j • liftG b (circuitMap (τ : ℝ) (p) C) (X j)) ≤
      liftZeta r b (δ : ℝ) := by
    have hz : liftZeta r b (δ : ℝ) = ((ζq : ℚ) : ℝ) := by rw [hζ]; unfold liftZeta; ring
    rw [hz]
    exact le_trans hbd (le_trans hmono hfin.le)
  have PM := polynomial_map C hwf hfo (τ : ℝ) hτ0' hτ1' (p) hpge
  have hk' : k ≤ 2 ^ a := le_trans hk (le_trans hμc hcard)
  have hK : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hrr : (1 + Nat.clog 2 (2 ^ a)) * ⌈128 * (3 * lam (τ : ℝ) + 1) ^ 2 / (δ : ℝ) ^ 2⌉₊ ≤ r := by
    rw [Nat.clog_pow 2 a (by norm_num)]
    have : ⌈128 * (3 * lam (τ : ℝ) + 1) ^ 2 / (δ : ℝ) ^ 2⌉₊ = R0Of τ δ := by
      rw [lam_cast]; unfold R0Of LQ; rw [← natCeil_cast]; push_cast; rfl
    rw [this, hr, Nat.mul_comm]
  obtain ⟨i, _, ℓ, hℓ⟩ := claim_4_2_fs (d := C.d) (k := k) (r := r) (b := b) (K := 2 ^ a)
    (circuitMap (τ : ℝ) (p) C) PM.1 (3 * lam (τ : ℝ)) (by linarith [lam_ge_one (τ : ℝ)])
    PM.2.2.2.2.1 (δ : ℝ) hδ0' hδ1' hK hk' hrr hb2 hbb P hP π hπ X hX hfix
  obtain ⟨s, hs, hXi⟩ := hXs i
  obtain ⟨x, hx, hco⟩ := hproj s hs
  obtain ⟨idx, hidx, hxe⟩ := distOf_support _ L x hx
  set pl := (L.getD idx (0, [])).2 with hpl
  have hy : layer (X i) ℓ ∈ Set.Icc (0 : Fin C.d → ℝ) 1 :=
    ⟨fun j => (hX i).1 (ℓ, j), fun j => (hX i).2 (ℓ, j)⟩
  have hlt : ∀ j : Fin C.d, ℓ.val * C.d + j.val < r * C.d * (m + 2) := fun j =>
    lt_aux ℓ.val C.d j.val r m j.isLt ℓ.isLt
  have hyv : ∀ j : Fin C.d, layer (X i) ℓ j = (((pl.getD 0 []).getD (ℓ.val * C.d + j.val) 0 : ℚ) : ℝ) := by
    intro j
    show X i (ℓ, j) = _
    rw [hXi, hco ℓ j, hxe]
    exact coord_ratProfile τ (p) r C.d m b M pad C.gates pl _ (hlt j)
  have hcnt := hgate _ hy hℓ
  obtain ⟨_, hchk, hdec⟩ := decode_correct τ γ (2 * p + 3) (by omega) C hwf hfo
  have hshape' : ∀ e ∈ L, e.2.length = 2 * p + 3 ∧
      ∀ i < 2 * p + 3, (e.2.getD i []).length = r * C.d * (m + 2) := by
    intro e he
    obtain ⟨h1, h2⟩ := hshape e he
    refine ⟨by rw [h1, buildGame_n], fun i hi => ?_⟩
    have := h2 ⟨i, by rw [buildGame_n]; exact hi⟩
    rw [this, buildGame_dim]
  have hℓd : (ℓ.val + 1) * C.d ≤ r * C.d * (m + 2) := le_aux ℓ.val C.d r m ℓ.isLt
  have hvget : ∀ j : Fin C.d, (((List.range C.d).map fun i =>
      ((L.getD idx (0, [])).2.getD 0 []).getD (ℓ.val * C.d + i) 0).getD j.val 0 : ℚ) =
      (pl.getD 0 []).getD (ℓ.val * C.d + j.val) 0 := by
    intro j
    simp [List.getD_eq_getElem?_getD, j.isLt, hpl]
  apply hdec L (r * C.d * (m + 2)) hshape' idx hidx ℓ.val hℓd
  rw [hchk _ (by simp)]
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    have h := hyv ⟨j, hj⟩
    have h0 := hy.1 ⟨j, hj⟩
    have h1 := hy.2 ⟨j, hj⟩
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    rw [h] at h0 h1
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  · have hfun : (fun j : Fin C.d => ((((List.range C.d).map fun i =>
        ((L.getD idx (0, [])).2.getD 0 []).getD (ℓ.val * C.d + i) 0).getD j.val 0 : ℚ) : ℝ)) =
        layer (X i) ℓ := by
      funext j; rw [hvget, hyv]
    rw [hfun]; exact hcnt
end CEPolytopeHard.Red.JCore
set_option autoImplicit false
namespace CEPolytopeHard.Red.JCore
open CorrelatedAuctionComplexity.Main
theorem natCeil_cast' (x : ℚ) : ⌈(x : ℝ)⌉₊ = ⌈x⌉₊ := by
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by exact_mod_cast Nat.le_ceil x)
  · exact Nat.ceil_le.mpr (by have := Nat.le_ceil (x : ℝ); exact_mod_cast this)
theorem rho_bound (q : ℕ) (ζ M : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) (hM1 : 1 ≤ M)
    (hM : M ≤ 64 * (3 * (q : ℝ) + 1) ^ 2 / ζ ^ 2 + 1) :
    4 / (ζ / (32 * ((q : ℝ) + 1) * M)) ^ 2 ≤
      (4 * (32 * ((q : ℝ) + 1) * (64 * (3 * (q : ℝ) + 1) ^ 2 + 1)) ^ 2) / ζ ^ 6 := by
  set X : ℝ := 64 * (3 * (q : ℝ) + 1) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hζ2 : ζ ^ 2 ≤ 1 := by nlinarith
  have hM' : M * ζ ^ 2 ≤ X + 1 := by
    have h := mul_le_mul_of_nonneg_right hM (by positivity : (0 : ℝ) ≤ ζ ^ 2)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at h
    nlinarith
  have hMz0 : 0 ≤ M * ζ ^ 2 := by positivity
  have hsq : (M * ζ ^ 2) ^ 2 ≤ (X + 1) ^ 2 := pow_le_pow_left₀ hMz0 hM' 2
  have hq0 : (0 : ℝ) < 32 * ((q : ℝ) + 1) := by positivity
  rw [div_pow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : 4 * (32 * ((q : ℝ) + 1) * M) ^ 2 * ζ ^ 6 =
      (4 * (32 * ((q : ℝ) + 1)) ^ 2 * (M * ζ ^ 2) ^ 2) * ζ ^ 2 := by ring
  have e2 : 4 * (32 * ((q : ℝ) + 1) * (X + 1)) ^ 2 * ζ ^ 2 =
      (4 * (32 * ((q : ℝ) + 1)) ^ 2 * (X + 1) ^ 2) * ζ ^ 2 := by ring
  rw [e1, e2]
  gcongr
theorem rho_param (q : ℕ) (δ : ℚ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    4 / ((rho0Of q (MOf q (zetaOf δ r b)) (zetaOf δ r b) : ℚ) : ℝ) ^ 2 ≤
      (4 * (32 * ((q : ℝ) + 1) * (64 * (3 * (q : ℝ) + 1) ^ 2 + 1)) ^ 2) *
        (16 * (r : ℝ) * (b : ℝ) ^ r / δ) ^ 6 := by
  have hδ0' : (0 : ℝ) < δ := by exact_mod_cast hδ0
  have hδ1' : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  set ζ : ℝ := ((zetaOf δ r b : ℚ) : ℝ) with hζ
  have hζe : ζ = (δ : ℝ) / (16 * r * (b : ℝ) ^ r) := by rw [hζ]; unfold zetaOf; push_cast; ring
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hbr : (1 : ℝ) ≤ (b : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hb)
  have hζ0 : 0 < ζ := by rw [hζe]; positivity
  have hζ1 : ζ ≤ 1 := by
    rw [hζe, div_le_one (by positivity)]; nlinarith
  set Mq := MOf q (zetaOf δ r b) with hMq
  have hMr : (Mq : ℝ) = (⌈64 * (3 * (q : ℝ) + 1) ^ 2 / ζ ^ 2⌉₊ : ℕ) := by
    rw [hMq]; unfold MOf; rw [← natCeil_cast']; push_cast; rfl
  have hM1 : (1 : ℝ) ≤ Mq := by
    rw [hMr]
    have : (0 : ℝ) < 64 * (3 * (q : ℝ) + 1) ^ 2 / ζ ^ 2 := by positivity
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr this))
  have hMle : (Mq : ℝ) ≤ 64 * (3 * (q : ℝ) + 1) ^ 2 / ζ ^ 2 + 1 := by
    rw [hMr]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hρ : ((rho0Of q Mq (zetaOf δ r b) : ℚ) : ℝ) = ζ / (32 * ((q : ℝ) + 1) * (Mq : ℝ)) := by
    unfold rho0Of; push_cast; rfl
  rw [hρ]
  refine le_trans (rho_bound q ζ Mq hζ0 hζ1 hM1 hMle) (le_of_eq ?_)
  rw [hζe]; field_simp
theorem logb_ceil_le (y : ℝ) (hy : 0 < y) (E : ℕ) (h : y ≤ (2 : ℝ) ^ E) :
    ⌈Real.logb 2 y⌉ ≤ (E : ℤ) := by
  apply Int.ceil_le.mpr
  rw [Real.logb_le_iff_le_rpow (by norm_num) hy]
  simpa [Real.rpow_natCast] using h
theorem eps_ge_pow (y : ℝ) (hy : 0 < y) (E : ℕ) (h : y ≤ (2 : ℝ) ^ E) :
    ((2 : ℝ) ^ E)⁻¹ ≤ (2 : ℝ) ^ (-⌈Real.logb 2 y⌉) := by
  have h1 := logb_ceil_le y hy E h
  rw [← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)
theorem eps_ge_half (y : ℝ) (hy : 0 < y) :
    1 / (2 * y) ≤ (2 : ℝ) ^ (-⌈Real.logb 2 y⌉) := by
  have h1 : (⌈Real.logb 2 y⌉ : ℝ) < Real.logb 2 y + 1 := Int.ceil_lt_add_one _
  have h2 : (2 : ℝ) ^ (-⌈Real.logb 2 y⌉) = (2 : ℝ) ^ (-(⌈Real.logb 2 y⌉ : ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  rw [h2]
  have h3 : (2 : ℝ) ^ (-(Real.logb 2 y + 1)) ≤ (2 : ℝ) ^ (-(⌈Real.logb 2 y⌉ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine le_trans (le_of_eq ?_) h3
  rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hy]
  simp; ring
theorem R0_pos (τ δ : ℚ) (hτ : 0 < τ) (hδ : 0 < δ) : 1 ≤ R0Of τ δ := by
  have hl : 1 ≤ lamQ τ := le_max_left _ _
  unfold R0Of
  apply Nat.one_le_iff_ne_zero.mpr
  apply Nat.pos_iff_ne_zero.mp
  apply Nat.ceil_pos.mpr
  unfold LQ; positivity
theorem b_pos (τ δ : ℚ) : 2 ≤ bOf τ δ := by
  unfold bOf
  have h := Nat.le_ceil (max (max 2 (2 * lamQ τ + 1)) (2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3))
  have h2 : (2 : ℚ) ≤ max (max 2 (2 * lamQ τ + 1)) (2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  exact_mod_cast le_trans h2 h
theorem M_pos (q : ℕ) (ζ : ℚ) (hζ : 0 < ζ) : 1 ≤ MOf q ζ := by
  unfold MOf
  apply Nat.one_le_iff_ne_zero.mpr
  apply Nat.pos_iff_ne_zero.mp
  apply Nat.ceil_pos.mpr
  positivity
theorem zeta_pos (δ : ℚ) (hδ : 0 < δ) (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) : 0 < zetaOf δ r b := by
  unfold zetaOf
  have : (0 : ℚ) < r := by exact_mod_cast hr
  have : (0 : ℚ) < b := by exact_mod_cast hb
  positivity
theorem y_pos (q : ℕ) (δ : ℚ) (hδ : 0 < δ) (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b) :
    (0 : ℝ) < 4 / ((rho0Of q (MOf q (zetaOf δ r b)) (zetaOf δ r b) : ℚ) : ℝ) ^ 2 := by
  have hz := zeta_pos δ hδ r b hr hb
  have hM : (0 : ℚ) < (MOf q (zetaOf δ r b) : ℚ) := by exact_mod_cast M_pos q _ hz
  have : 0 < rho0Of q (MOf q (zetaOf δ r b)) (zetaOf δ r b) := by
    unfold rho0Of; positivity
  have : (0 : ℝ) < ((rho0Of q (MOf q (zetaOf δ r b)) (zetaOf δ r b) : ℚ) : ℝ) := by exact_mod_cast this
  positivity
theorem rho_nat (q : ℕ) (δ : ℚ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (r b T : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hT : 1 / δ ≤ (T : ℚ)) :
    4 / ((rho0Of q (MOf q (zetaOf δ r b)) (zetaOf δ r b) : ℚ) : ℝ) ^ 2 ≤
      (((4 * (32 * (q + 1) * (64 * (3 * q + 1) ^ 2 + 1)) ^ 2) * (16 * r * b ^ r * T) ^ 6 : ℕ) : ℝ) := by
  refine le_trans (rho_param q δ hδ0 hδ1 r b hr hb) ?_
  have hδ0' : (0 : ℝ) < δ := by exact_mod_cast hδ0
  have hT' : 1 / (δ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h1 : 16 * (r : ℝ) * (b : ℝ) ^ r / δ ≤ 16 * r * (b : ℝ) ^ r * T := by
    rw [div_eq_mul_one_div]; gcongr
  push_cast
  gcongr
theorem twoPow_bound (Kq r b T d : ℕ) :
    Kq * (16 * r * b ^ r * T * d) ^ 6 ≤ 2 ^ (Kq + 6 * (4 + r + b * r + T + d)) := by
  have h1 : 16 * r * b ^ r * T * d ≤ 2 ^ 4 * 2 ^ r * 2 ^ (b * r) * 2 ^ T * 2 ^ d := by
    have hr := self_le_two_pow r
    have hT := self_le_two_pow T
    have hd := self_le_two_pow d
    have hb : b ^ r ≤ 2 ^ (b * r) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (self_le_two_pow b) r
    have : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [this]
    gcongr
  have h2 : 2 ^ 4 * 2 ^ r * 2 ^ (b * r) * 2 ^ T * 2 ^ d = 2 ^ (4 + r + b * r + T + d) := by
    simp only [← pow_add]
  rw [h2] at h1
  calc Kq * (16 * r * b ^ r * T * d) ^ 6 ≤ 2 ^ Kq * (2 ^ (4 + r + b * r + T + d)) ^ 6 :=
        Nat.mul_le_mul (self_le_two_pow Kq) (Nat.pow_le_pow_left h1 6)
    _ = 2 ^ (Kq + 6 * (4 + r + b * r + T + d)) := by rw [← pow_mul, ← pow_add]; ring_nf
theorem final_exp (y : ℝ) (hy : 0 < y) (E X : ℕ) (hyE : y ≤ (2 : ℝ) ^ E) (hX : E + 2 ≤ X) :
    3 * ((2 : ℝ) ^ X)⁻¹ ≤ (2 : ℝ) ^ (-⌈Real.logb 2 y⌉) := by
  refine le_trans ?_ (eps_ge_pow y hy E hyE)
  have h : (3 : ℝ) * 2 ^ E ≤ 2 ^ X := by
    have : (2 : ℝ) ^ X = 2 ^ (X - (E + 2)) * (2 ^ E * 4) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
    rw [this]
    have : (1 : ℝ) ≤ 2 ^ (X - (E + 2)) := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) < 2 ^ E := by positivity
    nlinarith
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith
theorem param_bounds (τ δ : ℚ) (hδ0 : 0 < δ) (T D : ℕ) (hinv : 1 / δ ≤ (T : ℚ) * D) :
    R0Of τ δ ≤ ⌈128 * (LQ τ + 1) ^ 2⌉₊ * T ^ 2 * D ^ 2 ∧
    bOf τ δ ≤ ⌈max 2 (2 * lamQ τ + 1)⌉₊ + ⌈2 ^ 14 * (LQ τ + 1) ^ 2⌉₊ * T ^ 3 * D ^ 3 := by
  have hl : 1 ≤ lamQ τ := le_max_left _ _
  have hinv0 : 0 ≤ 1 / δ := by positivity
  constructor
  · unfold R0Of
    apply Nat.ceil_le.mpr
    have e : 128 * (LQ τ + 1) ^ 2 / δ ^ 2 = 128 * (LQ τ + 1) ^ 2 * (1 / δ) ^ 2 := by ring
    rw [e]; push_cast
    have h1 : 128 * (LQ τ + 1) ^ 2 ≤ (⌈128 * (LQ τ + 1) ^ 2⌉₊ : ℚ) := Nat.le_ceil _
    have h2 : (1 / δ) ^ 2 ≤ ((T : ℚ) * D) ^ 2 := pow_le_pow_left₀ hinv0 hinv 2
    calc 128 * (LQ τ + 1) ^ 2 * (1 / δ) ^ 2 ≤ (⌈128 * (LQ τ + 1) ^ 2⌉₊ : ℚ) * ((T : ℚ) * D) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  · unfold bOf
    apply Nat.ceil_le.mpr
    push_cast
    have hV' : max 2 (2 * lamQ τ + 1) ≤ (⌈max 2 (2 * lamQ τ + 1)⌉₊ : ℚ) := Nat.le_ceil _
    have hW' : 2 ^ 14 * (LQ τ + 1) ^ 2 ≤ (⌈2 ^ 14 * (LQ τ + 1) ^ 2⌉₊ : ℚ) := Nat.le_ceil _
    have h3 : (1 / δ) ^ 3 ≤ ((T : ℚ) * D) ^ 3 := pow_le_pow_left₀ hinv0 hinv 3
    have e : 2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3 = 2 ^ 14 * (LQ τ + 1) ^ 2 * (1 / δ) ^ 3 := by ring
    have h4 : 2 ^ 14 * (LQ τ + 1) ^ 2 / δ ^ 3 ≤
        (⌈2 ^ 14 * (LQ τ + 1) ^ 2⌉₊ : ℚ) * (T : ℚ) ^ 3 * (D : ℚ) ^ 3 := by
      rw [e]
      calc 2 ^ 14 * (LQ τ + 1) ^ 2 * (1 / δ) ^ 3 ≤ (⌈2 ^ 14 * (LQ τ + 1) ^ 2⌉₊ : ℚ) * ((T : ℚ) * D) ^ 3 :=
            mul_le_mul hW' h3 (by positivity) (by positivity)
        _ = _ := by ring
    have hV0 : (0 : ℚ) ≤ (⌈max 2 (2 * lamQ τ + 1)⌉₊ : ℚ) := by positivity
    have hW0 : (0 : ℚ) ≤ (⌈2 ^ 14 * (LQ τ + 1) ^ 2⌉₊ : ℚ) * (T : ℚ) ^ 3 * (D : ℚ) ^ 3 := by positivity
    apply max_le <;> linarith
theorem exp_arith (U T V W A Kq n d N r b R0 : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) (hN : n + 2 ≤ N)
    (hR0 : R0 ≤ U * T ^ 2 * d ^ 2) (hr : r = R0 * (1 + A * n)) (hb : b ≤ V + W * T ^ 3 * d ^ 3) :
    Kq + 6 * (4 + r + b * r + T + d) + 2 ≤
      N ^ (6 + (Kq + 6 * (4 + U * T ^ 2 * (1 + A) + (V + W * T ^ 3) * (U * T ^ 2 * (1 + A)) + T + 1) + 2)) +
        (6 + (Kq + 6 * (4 + U * T ^ 2 * (1 + A) + (V + W * T ^ 3) * (U * T ^ 2 * (1 + A)) + T + 1) + 2)) := by
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = U * T ^ 2 * (1 + A) := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb, cb = V + W * T ^ 3 := ⟨_, rfl⟩
  rw [← hcr, ← hcb]
  obtain ⟨c, hc⟩ : ∃ c, c = Kq + 6 * (4 + cr + cb * cr + T + 1) := ⟨_, rfl⟩
  rw [← hc]
  have hn : 1 ≤ n := le_trans hd hdn
  have hn3 : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hn1 : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ hn
  have hnn : n ≤ n ^ 6 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hrB : r ≤ cr * n ^ 3 := by
    rw [hr, hcr]
    have h1 : 1 + A * n ≤ (1 + A) * n := by nlinarith
    have h2 : d ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hdn 2
    calc R0 * (1 + A * n) ≤ (U * T ^ 2 * n ^ 2) * ((1 + A) * n) :=
          Nat.mul_le_mul (le_trans hR0 (Nat.mul_le_mul_left _ h2)) h1
      _ = U * T ^ 2 * (1 + A) * n ^ 3 := by ring
  have hbB' : b ≤ cb * n ^ 3 := by
    rw [hcb]
    have h2 : d ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hdn 3
    have h3 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn
    have h4 := Nat.mul_le_mul_left (W * T ^ 3) h2
    have h5 : V ≤ V * n ^ 3 := Nat.le_mul_of_pos_right _ h3
    calc b ≤ V + W * T ^ 3 * d ^ 3 := hb
      _ ≤ V * n ^ 3 + W * T ^ 3 * n ^ 3 := Nat.add_le_add h5 h4
      _ = (V + W * T ^ 3) * n ^ 3 := by ring
  have hbr : b * r ≤ cb * cr * n ^ 6 := by
    calc b * r ≤ (cb * n ^ 3) * (cr * n ^ 3) := Nat.mul_le_mul hbB' hrB
      _ = cb * cr * n ^ 6 := by ring
  have hr6 : r ≤ cr * n ^ 6 := le_trans hrB (Nat.mul_le_mul_left _ hn3)
  have hEc : Kq + 6 * (4 + r + b * r + T + d) + 2 ≤ (c + 2) * n ^ 6 := by
    have e : (c + 2) * n ^ 6 = Kq * n ^ 6 + 6 * (4 * n ^ 6 + cr * n ^ 6 + cb * cr * n ^ 6 + T * n ^ 6 + n ^ 6)
        + 2 * n ^ 6 := by rw [hc]; ring
    rw [e]
    have a1 : Kq ≤ Kq * n ^ 6 := Nat.le_mul_of_pos_right _ hn1
    have a2 : 4 ≤ 4 * n ^ 6 := Nat.le_mul_of_pos_right _ hn1
    have a3 : T ≤ T * n ^ 6 := Nat.le_mul_of_pos_right _ hn1
    have a4 : d ≤ n ^ 6 := le_trans hdn hnn
    omega
  have hN6 : n ^ 6 ≤ N ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hN2 : 2 ^ (c + 2) ≤ N ^ (c + 2) := Nat.pow_le_pow_left (by omega) _
  have hcc : c + 2 ≤ 2 ^ (c + 2) := self_le_two_pow _
  calc Kq + 6 * (4 + r + b * r + T + d) + 2 ≤ (c + 2) * n ^ 6 := hEc
    _ ≤ N ^ (c + 2) * N ^ 6 := Nat.mul_le_mul (le_trans hcc hN2) hN6
    _ = N ^ (6 + (c + 2)) := by rw [← pow_add]; ring_nf
    _ ≤ _ := Nat.le_add_right _ _
theorem eps_exp (τ : ℚ) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (A : ℕ) :
    ∃ k : ℕ, ∀ n d N r b : ℕ, 1 ≤ d → d ≤ n → n + 2 ≤ N →
      r = R0Of τ (deltaOf (τ / 4) 1 d) * (1 + A * n) → b = bOf τ (deltaOf (τ / 4) 1 d) →
      3 * ((2 : ℝ) ^ (N ^ k + k))⁻¹ ≤ (2 : ℝ) ^ (-⌈Real.logb 2 (4 / ((rho0Of (2 * pOf τ + 1)
        (MOf (2 * pOf τ + 1) (zetaOf (deltaOf (τ / 4) 1 d) r b)) (zetaOf (deltaOf (τ / 4) 1 d) r b) : ℚ) : ℝ) ^ 2)⌉) := by
  obtain ⟨T, hT⟩ : ∃ T, T = ⌈4 / τ⌉₊ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * pOf τ + 1 := ⟨_, rfl⟩
  rw [← hq]
  refine ⟨6 + ((4 * (32 * (q + 1) * (64 * (3 * q + 1) ^ 2 + 1)) ^ 2) + 6 * (4 + ⌈128 * (LQ τ + 1) ^ 2⌉₊ * T ^ 2 * (1 + A) +
      (⌈max 2 (2 * lamQ τ + 1)⌉₊ + ⌈2 ^ 14 * (LQ τ + 1) ^ 2⌉₊ * T ^ 3) * (⌈128 * (LQ τ + 1) ^ 2⌉₊ * T ^ 2 * (1 + A)) +
      T + 1) + 2), fun n d N r b hd hdn hN hr hb => ?_⟩
  generalize hδdef : deltaOf (τ / 4) 1 d = δ at hr hb ⊢
  have hdq : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hδ : δ = τ / 4 / d := by
    rw [← hδdef]; unfold deltaOf; rw [Nat.max_eq_left hd, pow_one]
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; linarith
  have hinv : 1 / δ ≤ (T : ℚ) * d := by
    have e : 1 / δ = 4 / τ * d := by rw [hδ]; field_simp
    rw [e, hT]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  obtain ⟨hR0, hbB⟩ := param_bounds τ δ hδ0 T d hinv
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := R0_pos τ δ hτ0 hδ0; omega) (by omega))
  have hb1 : 1 ≤ b := by rw [hb]; have := b_pos τ δ; omega
  have hTd : 1 / δ ≤ ((T * d : ℕ) : ℚ) := by push_cast; exact hinv
  have hy := rho_nat q δ hδ0 hδ1 r b (T * d) hr1 hb1 hTd
  have hW2 := twoPow_bound (4 * (32 * (q + 1) * (64 * (3 * q + 1) ^ 2 + 1)) ^ 2) r b T d
  have hyE : 4 / ((rho0Of q (MOf q (zetaOf δ r b)) (zetaOf δ r b) : ℚ) : ℝ) ^ 2 ≤
      (2 : ℝ) ^ ((4 * (32 * (q + 1) * (64 * (3 * q + 1) ^ 2 + 1)) ^ 2) + 6 * (4 + r + b * r + T + d)) := by
    refine le_trans hy ?_
    rw [show 16 * r * b ^ r * (T * d) = 16 * r * b ^ r * T * d by ring]
    exact_mod_cast hW2
  have hX := exp_arith ⌈128 * (LQ τ + 1) ^ 2⌉₊ T ⌈max 2 (2 * lamQ τ + 1)⌉₊ ⌈2 ^ 14 * (LQ τ + 1) ^ 2⌉₊ A
    (4 * (32 * (q + 1) * (64 * (3 * q + 1) ^ 2 + 1)) ^ 2) n d N r b (R0Of τ δ) hd hdn hN hR0 hr
    (by rw [hb]; exact hbB)
  exact final_exp _ (y_pos q δ hδ0 r b hr1 hb1) _ _ hyE hX
theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 (n + 1) ≤ 2 * (n + 1) := by
  rcases h : Nat.clog 2 (n + 1) with _ | k
  · rw [pow_zero]; omega
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h
    · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (x := n + 1) (by norm_num) (by omega)
      rw [h] at h1
      simp only [Nat.pred_succ] at h1
      rw [pow_succ]; omega
theorem poly_arith (Kq R0 A b0 β T n N r : ℕ) (hb0 : b0 ≤ 2 ^ β) (hN : n + 2 ≤ N)
    (hr : r = R0 * (1 + A * (Nat.clog 2 (n + 1) + 1))) :
    6 * (Kq * (16 * r * b0 ^ r * T) ^ 6) ≤
      N ^ ((6 + 6 * (β * R0 * A)) + 6 * (Kq * 16 ^ 6 * (R0 * (1 + A)) ^ 6 * b0 ^ (6 * (R0 * (1 + A))) *
        2 ^ (6 * (β * R0 * A)) * T ^ 6)) := by
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = Kq * 16 ^ 6 * (R0 * (1 + A)) ^ 6 * b0 ^ (6 * (R0 * (1 + A))) *
      2 ^ (6 * (β * R0 * A)) * T ^ 6 := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = 6 + 6 * (β * R0 * A) := ⟨_, rfl⟩
  rw [← hK1, ← hE']
  obtain ⟨cl, hcl⟩ : ∃ cl, cl = Nat.clog 2 (n + 1) := ⟨_, rfl⟩
  rw [← hcl] at hr
  have hcln : cl ≤ n := hcl ▸ clog_le_self n
  have h2cl : 2 ^ cl ≤ 2 * (n + 1) := hcl ▸ two_pow_clog_le n
  have hrB : r ≤ R0 * (1 + A) * (n + 1) := by
    rw [hr]
    have : 1 + A * (cl + 1) ≤ (1 + A) * (n + 1) := by nlinarith
    calc R0 * (1 + A * (cl + 1)) ≤ R0 * ((1 + A) * (n + 1)) := Nat.mul_le_mul_left _ this
      _ = R0 * (1 + A) * (n + 1) := by ring
  have hbr : b0 ^ r ≤ b0 ^ (R0 * (1 + A)) * (2 ^ (β * R0 * A) * (n + 1) ^ (β * R0 * A)) := by
    rw [hr]
    have e : R0 * (1 + A * (cl + 1)) = R0 * (1 + A) + cl * (R0 * A) := by ring
    rw [e, pow_add, pow_mul b0 cl (R0 * A)]
    apply Nat.mul_le_mul_left
    have h1 : b0 ^ cl ≤ (2 * (n + 1)) ^ β := by
      calc b0 ^ cl ≤ (2 ^ β) ^ cl := Nat.pow_le_pow_left hb0 _
        _ = (2 ^ cl) ^ β := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (2 * (n + 1)) ^ β := Nat.pow_le_pow_left h2cl _
    calc (b0 ^ cl) ^ (R0 * A) ≤ ((2 * (n + 1)) ^ β) ^ (R0 * A) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (β * R0 * A) * (n + 1) ^ (β * R0 * A) := by
          rw [← pow_mul, mul_pow, mul_assoc β]
  have key : Kq * (16 * r * b0 ^ r * T) ^ 6 ≤ K1 * (n + 1) ^ E' := by
    calc Kq * (16 * r * b0 ^ r * T) ^ 6 ≤
        Kq * (16 * (R0 * (1 + A) * (n + 1)) *
          (b0 ^ (R0 * (1 + A)) * (2 ^ (β * R0 * A) * (n + 1) ^ (β * R0 * A))) * T) ^ 6 := by
          gcongr
      _ = K1 * (n + 1) ^ E' := by
          rw [hK1, hE']
          simp only [mul_pow, ← pow_mul, pow_add]
          ring
  have h1 : 6 * K1 ≤ 2 ^ (6 * K1) := self_le_two_pow _
  have h2 : 2 ^ (6 * K1) ≤ (n + 2) ^ (6 * K1) := Nat.pow_le_pow_left (by omega) _
  have h3 : (n + 1) ^ E' ≤ (n + 2) ^ E' := Nat.pow_le_pow_left (by omega) _
  calc 6 * (Kq * (16 * r * b0 ^ r * T) ^ 6) ≤ 6 * (K1 * (n + 1) ^ E') := Nat.mul_le_mul_left _ key
    _ = (6 * K1) * (n + 1) ^ E' := by ring
    _ ≤ (n + 2) ^ (6 * K1) * (n + 2) ^ E' := Nat.mul_le_mul (le_trans h1 h2) h3
    _ = (n + 2) ^ (E' + 6 * K1) := by rw [← pow_add, Nat.add_comm (6 * K1)]
    _ ≤ N ^ (E' + 6 * K1) := Nat.pow_le_pow_left hN _
theorem final_poly (y : ℝ) (hy : 0 < y) (Wn N c : ℕ) (hyW : y ≤ (Wn : ℝ)) (hN : 1 ≤ N)
    (h6 : 6 * Wn ≤ N ^ c) : 3 * (N : ℝ) ^ (-(c : ℝ)) ≤ (2 : ℝ) ^ (-⌈Real.logb 2 y⌉) := by
  refine le_trans ?_ (eps_ge_half y hy)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW6' : 6 * (Wn : ℝ) ≤ (N : ℝ) ^ c := by exact_mod_cast h6
  rw [Real.rpow_neg hN0.le, Real.rpow_natCast]
  have hNc : (0 : ℝ) < (N : ℝ) ^ c := by positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ hNc (by positivity)]
  nlinarith
theorem eps_poly (τ γ : ℚ) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 4) (hγ0 : 0 < γ) (hγ1 : γ < 1) (A : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ n d N r b : ℕ, n + 2 ≤ N →
      r = R0Of τ (deltaOf (γ * τ / 8) 0 d) * (1 + A * (Nat.clog 2 (n + 1) + 1)) →
      b = bOf τ (deltaOf (γ * τ / 8) 0 d) →
      3 * (N : ℝ) ^ (-(c : ℝ)) ≤ (2 : ℝ) ^ (-⌈Real.logb 2 (4 / ((rho0Of (2 * pOf τ + 1)
        (MOf (2 * pOf τ + 1) (zetaOf (deltaOf (γ * τ / 8) 0 d) r b))
          (zetaOf (deltaOf (γ * τ / 8) 0 d) r b) : ℚ) : ℝ) ^ 2)⌉) := by
  have hδe : ∀ d, deltaOf (γ * τ / 8) 0 d = γ * τ / 8 := by intro d; unfold deltaOf; simp
  simp only [hδe]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = γ * τ / 8 := ⟨_, rfl⟩
  rw [← hδ]
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; nlinarith
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * pOf τ + 1 := ⟨_, rfl⟩
  rw [← hq]
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = R0Of τ δ := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b0, b0 = bOf τ δ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ⌈1 / δ⌉₊ := ⟨_, rfl⟩
  rw [← hR0, ← hb0]
  have hR01 : 1 ≤ R0 := hR0 ▸ R0_pos τ δ hτ0 hδ0
  have hb02 : 2 ≤ b0 := hb0 ▸ b_pos τ δ
  refine ⟨(6 + 6 * (Nat.clog 2 b0 * R0 * A)) + 6 * ((4 * (32 * (q + 1) * (64 * (3 * q + 1) ^ 2 + 1)) ^ 2) *
      16 ^ 6 * (R0 * (1 + A)) ^ 6 * b0 ^ (6 * (R0 * (1 + A))) * 2 ^ (6 * (Nat.clog 2 b0 * R0 * A)) * T ^ 6),
    by omega, fun n d N r b hN hr hb => ?_⟩
  subst b
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hb1 : 1 ≤ b0 := by omega
  have hy := rho_nat q δ hδ0 hδ1 r b0 T hr1 hb1 (hT ▸ Nat.le_ceil _)
  have h6 := poly_arith (4 * (32 * (q + 1) * (64 * (3 * q + 1) ^ 2 + 1)) ^ 2) R0 A b0 (Nat.clog 2 b0) T n N r
    (Nat.le_pow_clog (by norm_num) _) hN hr
  exact final_poly _ (y_pos q δ hδ0 r b0 hr1 hb1) _ N _ hy (by omega) h6
end CEPolytopeHard.Red.JCore
set_option autoImplicit false
namespace CEPolytopeHard.Red.JCore
open CorrelatedAuctionComplexity.Main
theorem shape_conv (τ : ℚ) (p r d m b M pad : ℕ) (gates : List GGate) (L : List (ℚ × List (List ℚ)))
    (h : ∀ x ∈ L, (buildGame τ p r d m b M pad gates).Shaped x.2) :
    ∀ e ∈ L, e.2.length = 2 * p + 3 ∧ ∀ i < 2 * p + 3, (e.2.getD i []).length = r * d * (m + 2) := by
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  refine ⟨by rw [h1, buildGame_n], fun i hi => ?_⟩
  have := h2 ⟨i, by rw [buildGame_n]; exact hi⟩
  rw [this, buildGame_dim]
theorem answer_d0 (τ γ : ℚ) (n₀ : ℕ) (hn₀ : 1 ≤ n₀) (C : GCircuit) (hwf : C.WellFormed)
    (hfo : C.FanOutTwo) (hd : C.d = 0) (dim : ℕ) (L : List (ℚ × List (List ℚ)))
    (hsh : ∀ e ∈ L, e.2.length = n₀ ∧ ∀ i < n₀, (e.2.getD i []).length = dim)
    (hsum : (L.map Prod.fst).sum = 1) :
    (gcircuitProblem (τ : ℝ) (γ : ℝ)).answer C.encode (decodePair τ γ n₀ (C.encode, encodeDist L)) := by
  obtain ⟨_, _, hdec⟩ := decode_correct τ γ n₀ hn₀ C hwf hfo
  have hL : 0 < L.length := by
    rcases L with _ | ⟨x, L⟩
    · simp at hsum
    · simp
  have hg : C.gates = [] := List.eq_nil_of_length_eq_zero hd
  apply hdec L dim hsh 0 hL 0 (by rw [hd]; omega)
  rw [hd, hg]
  simp [checkQ]
theorem card_bound (N : ℕ) (C : ℝ) (hC : 1 ≤ C) (X : ℕ) (hN : 1 ≤ N) (hNX : N ^ ⌈C⌉₊ ≤ X)
    (c : ℕ) (hc : (c : ℝ) ≤ (N : ℝ) ^ C) : c ≤ X := by
  have h1 : (N : ℝ) ^ C ≤ (N : ℝ) ^ ((⌈C⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (Nat.le_ceil C)
  rw [Real.rpow_natCast] at h1
  have h2 : ((N ^ ⌈C⌉₊ : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hNX
  push_cast at h2
  exact_mod_cast le_trans hc (le_trans h1 h2)
theorem mk_p (τ δc : ℚ) (e a d : ℕ) : (mkParams τ δc e a d).p = pOf τ := rfl
theorem mk_r (τ δc : ℚ) (e a d : ℕ) :
    (mkParams τ δc e a d).r = R0Of τ (deltaOf δc e d) * (1 + a) := rfl
theorem mk_b (τ δc : ℚ) (e a d : ℕ) : (mkParams τ δc e a d).b = bOf τ (deltaOf δc e d) := rfl
theorem mk_M (τ δc : ℚ) (e a d : ℕ) : (mkParams τ δc e a d).M =
    MOf (2 * pOf τ + 1) (zetaOf (deltaOf δc e d) (mkParams τ δc e a d).r (mkParams τ δc e a d).b) := rfl
theorem mk_game (τ δc : ℚ) (e a n : ℕ) (gates : List GGate) :
    gameOf τ δc e a n gates = buildGame τ (pOf τ) (mkParams τ δc e a gates.length).r gates.length
      (mkParams τ δc e a gates.length).m (mkParams τ δc e a gates.length).b
      (mkParams τ δc e a gates.length).M n gates := rfl
theorem prefix_len (h : ℕ → ℕ) (s : Bits) : (prefixBy h s).length = h s.length + 1 + s.length := by
  simp [prefixBy]; ring
theorem core_generic (τ γ δc : ℚ) (h0 : 0 < τ) (h1 : τ < 1 / 4) (e : ℕ) (h : ℕ → ℕ)
    (C : ℝ) (hC : 1 ≤ C) (εf : ℕ → ℝ) (g : List (Option (Bool ⊕ Bool)) → List Bool)
    (hpre : CookPvsNP.PolyTimeComputable (prefixBy h))
    (hinst : CookPvsNP.PolyTimeComputable (instMapCore τ δc e))
    (hg : CookPvsNP.PolyTimeComputable g)
    (hgdec : ∀ s t : List Bool, g (inputAnswer s t) = decodePair τ γ (2 * pOf τ + 3) (s, t))
    (hδ : ∀ d, 1 ≤ d → 0 < deltaOf δc e d ∧ deltaOf δc e d ≤ 1)
    (hgate : ∀ Cc : GCircuit, Cc.WellFormed → Cc.FanOutTwo → 1 ≤ Cc.d →
      ∀ y ∈ Set.Icc (0 : Fin Cc.d → ℝ) 1,
      nnorm (circuitMap (τ : ℝ) (pOf τ) Cc y - y) ≤ ((deltaOf δc e Cc.d : ℚ) : ℝ) →
      (1 - (γ : ℝ)) * (Cc.d : ℝ) ≤ ({i : Fin Cc.d | GateSat (τ : ℝ) Cc y i}.ncard : ℝ))
    (hsize : ∀ n N : ℕ, 1 ≤ n → N ≤ (h n + 1 + n) ^ (Classical.choose (polyTime_length _ hinst)) +
        Classical.choose (polyTime_length _ hinst) → N ^ ⌈C⌉₊ ≤ 2 ^ h n)
    (ha : ∀ n, 1 ≤ n → 1 ≤ h n)
    (heps : ∀ n d N : ℕ, 1 ≤ d → d ≤ n → n + 2 ≤ N →
      3 * εf N ≤ (2 : ℝ) ^ (-⌈Real.logb 2 (4 / ((rho0Of (2 * pOf τ + 1)
        (MOf (2 * pOf τ + 1) (zetaOf (deltaOf δc e d) (R0Of τ (deltaOf δc e d) * (1 + h n))
          (bOf τ (deltaOf δc e d)))) (zetaOf (deltaOf δc e d) (R0Of τ (deltaOf δc e d) * (1 + h n))
          (bOf τ (deltaOf δc e d))) : ℚ) : ℝ) ^ 2)⌉))
    (hε0 : ∀ N, 0 ≤ εf N) :
    CardinalMatching.SearchReduces (gcircuitProblem (τ : ℝ) (γ : ℝ))
      (ceProblem (2 * pOf τ + 3) C εf) := by
  have hkI := Classical.choose_spec (polyTime_length _ hinst)
  refine ⟨instMapCore τ δc e ∘ prefixBy h, g,
    CookPvsNP.polyTimeComputable_comp _ _ hpre hinst, hg, ?_⟩
  rintro s ⟨Cc, rfl, hwf, hfo⟩
  have hparse := (decode_correct τ γ (2 * pOf τ + 3) (by omega) Cc hwf hfo).1
  have hfs : (instMapCore τ δc e ∘ prefixBy h) Cc.encode =
      (gameOf τ δc e (h Cc.encode.length) Cc.encode.length Cc.gates).encode := by
    simp only [Function.comp]; rw [instMap_prefix, hparse]
  have hτ' : (4 * lam (τ : ℝ) / τ) ^ 2 ≤ ((pOf τ : ℕ) : ℝ) := pOf_ge τ
  have hn1 := circuit_d_le Cc
  have hn : 1 ≤ Cc.encode.length := by omega
  have hr1 : ∀ hd : 1 ≤ Cc.d, 1 ≤ (mkParams τ δc e (h Cc.encode.length) Cc.gates.length).r := by
    intro hd
    rw [mk_r]
    have := R0_pos τ (deltaOf δc e Cc.gates.length) h0 (hδ _ hd).1
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hb1 : 1 ≤ (mkParams τ δc e (h Cc.encode.length) Cc.gates.length).b := by
    rw [mk_b]; have := b_pos τ (deltaOf δc e Cc.gates.length); omega
  have hM1 : ∀ hd : 1 ≤ Cc.d, 1 ≤ (mkParams τ δc e (h Cc.encode.length) Cc.gates.length).M := by
    intro hd
    rw [mk_M]
    exact M_pos _ _ (zeta_pos _ (hδ _ hd).1 _ _ (hr1 hd) hb1)
  have hbc := fun hd : 1 ≤ Cc.d => build_correct τ h0 h1 (pOf τ) hτ'
    (mkParams τ δc e (h Cc.encode.length) Cc.gates.length).r
    (mkParams τ δc e (h Cc.encode.length) Cc.gates.length).m
    (mkParams τ δc e (h Cc.encode.length) Cc.gates.length).b
    (mkParams τ δc e (h Cc.encode.length) Cc.gates.length).M Cc.encode.length
    (hr1 hd) hb1 (hM1 hd) Cc hwf hfo hd
  have hvalid : (gameOf τ δc e (h Cc.encode.length) Cc.encode.length Cc.gates).Valid ∧
      (gameOf τ δc e (h Cc.encode.length) Cc.encode.length Cc.gates).n = 2 * pOf τ + 3 := by
    rcases Nat.eq_zero_or_pos Cc.d with hd0 | hd
    · have hg0 : Cc.gates = [] := List.eq_nil_of_length_eq_zero hd0
      rw [hg0, mk_game]; exact d0_valid τ _ _ _ _ _ _
    · rw [mk_game]; exact ⟨(hbc hd).1, (hbc hd).2.1⟩
  refine ⟨by rw [hfs]; exact ⟨_, rfl, hvalid.1, hvalid.2⟩, fun t ht => ?_⟩
  obtain ⟨G', hG', _, _, L, rfl, hshape, _, hsum, hce, hcard⟩ := ht
  rw [hfs] at hG'
  have hGG := encode_inj _ G' hG'
  subst hGG
  have hgd := hgdec Cc.encode (encodeDist L)
  unfold inputAnswer at hgd
  rw [hgd]
  rw [mk_game] at hshape
  have hsh := shape_conv τ _ _ _ _ _ _ _ _ L hshape
  rcases Nat.eq_zero_or_pos Cc.d with hd0 | hd
  · exact answer_d0 τ γ (2 * pOf τ + 3) (by omega) Cc hwf hfo hd0 _ L hsh hsum
  · rw [hfs, mk_game] at hce hcard
    have hdn : Cc.d ≤ Cc.encode.length := by omega
    have hN := (hbc hd).2.2.1
    have hcard' := card_bound _ C hC (2 ^ h Cc.encode.length) (le_trans (Nat.le_add_left 1 (Cc.encode.length + 1)) hN) (by
        have hw := hkI (prefixBy h Cc.encode)
        have hfs' := hfs
        simp only [Function.comp] at hfs'
        rw [hfs', prefix_len, mk_game] at hw
        exact hsize _ _ hn hw) _ hcard
    have hε := heps Cc.encode.length Cc.d _ hd hdn hN
    exact chain τ γ (deltaOf δc e Cc.d) h0 h1 (h Cc.encode.length) Cc.encode.length (pOf τ) _ _ _ _
      (ha _ hn) Cc hwf hfo hd (hδ _ hd).1 (hδ _ hd).2 rfl (mk_r _ _ _ _ _) (mk_b _ _ _ _ _) rfl rfl
      (hgate Cc hwf hfo hd) _ (hε0 _) hε L hshape hce hcard'
theorem core_poly_J (τ γ : ℚ) (h0 : 0 < τ) (h1 : τ < 1 / 4) (g0 : 0 < γ) (g1 : γ < 1) :
    ∃ n₀ : ℕ, ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧
      CardinalMatching.SearchReduces (gcircuitProblem (τ : ℝ) (γ : ℝ))
        (ceProblem n₀ C (fun N => (N : ℝ) ^ (-c))) := by
  refine ⟨2 * pOf τ + 3, fun C hC => ?_⟩
  have hδc : (0 : ℚ) < γ * τ / 8 := by positivity
  have hinst := poly_inst τ (γ * τ / 8) h0 hδc 0
  obtain ⟨c, hc0, hk⟩ := eps_poly τ γ h0 h1 g0 g1
    (2 ^ (2 * (Classical.choose (polyTime_length _ hinst) * ⌈C⌉₊) + 3))
  obtain ⟨_, hpre, g, hg, hgdec⟩ := poly_dec τ γ (2 * pOf τ + 3)
    (2 ^ (2 * (Classical.choose (polyTime_length _ hinst) * ⌈C⌉₊) + 3))
  have hτ0' : (0 : ℝ) < τ := by exact_mod_cast h0
  have hτ1' : (τ : ℝ) < 1 / 4 := by
    have : (τ : ℝ) < ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast h1
    simpa using this
  have hg0' : (0 : ℝ) < γ := by exact_mod_cast g0
  have hg1' : (γ : ℝ) < 1 := by exact_mod_cast g1
  refine ⟨(c : ℝ), by exact_mod_cast hc0, ?_⟩
  exact core_generic τ γ (γ * τ / 8) h0 h1 0 _ C hC _ g hpre hinst hg hgdec
    (fun d _ => by
      unfold deltaOf
      simp only [pow_zero, div_one]
      exact ⟨hδc, by nlinarith⟩)
    (fun Cc hwf hfo hd y hy hfix => by
      have hδr : ((deltaOf (γ * τ / 8) 0 Cc.d : ℚ) : ℝ) = (γ : ℝ) * τ / 8 := by
        unfold deltaOf; simp only [pow_zero, div_one]; push_cast; ring
      rw [hδr] at hfix
      exact (pcp_decoding Cc hwf hfo (τ : ℝ) (γ : ℝ) hτ0' hτ1' hg0' hg1' (pOf τ) (pOf_ge τ)
        ((γ : ℝ) * τ / 8) (by positivity) (by nlinarith) y hy hfix).2.2.2)
    (fun n N _ hN => le_trans (Nat.pow_le_pow_left hN _) (size_poly _ ⌈C⌉₊ n))
    (fun n _ => Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (by omega)))
    (fun n d N _ _ hN => hk n d N _ _ hN rfl rfl)
    (fun N => by positivity)
end CEPolytopeHard.Red.JCore
open CEPolytopeHard CEPolytopeHard.Red in
theorem solution (τ γ : ℚ) (h0 : 0 < τ) (h1 : τ < 1 / 4) (g0 : 0 < γ) (g1 : γ < 1) :
    ∃ n₀ : ℕ, ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧
      CardinalMatching.SearchReduces (gcircuitProblem (τ : ℝ) (γ : ℝ))
        (ceProblem n₀ C (fun N => (N : ℝ) ^ (-c))) :=
  CEPolytopeHard.Red.JCore.core_poly_J τ γ h0 h1 g0 g1
