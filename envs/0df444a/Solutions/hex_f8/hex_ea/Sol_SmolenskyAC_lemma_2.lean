-- Prove2me | solution 1 for SmolenskyAC.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T09:52:59.196598+00:00
-- url     : https://prove2.me/submissions/eba2ce7e-46d8-480d-b7c6-788ee4c50b5f

import Mathlib
import Definitions.hex_20.hex_26.Def_SmolenskyAC_Circuit
import Definitions.hex_02.hex_ed.Def_SmolenskyAC_Easy

set_option autoImplicit false

namespace SmolenskyAC

open MvPolynomial

lemma eval_bind₁' {F : Type*} [Field F] {m n : ℕ} (x : Fin n → F)
    (Q : Fin m → MvPolynomial (Fin n) F) (P : MvPolynomial (Fin m) F) :
    eval x (bind₁ Q P) = eval (fun t => eval x (Q t)) P := by
  rw [show (eval x : MvPolynomial (Fin n) F →+* F) = eval₂Hom (RingHom.id F) x from rfl,
    eval₂Hom_bind₁]
  rfl

lemma totalDegree_bind₁_le' {F : Type*} [Field F] {m n : ℕ} (P : MvPolynomial (Fin m) F)
    (Q : Fin m → MvPolynomial (Fin n) F) (a b : ℕ) (hP : P.totalDegree ≤ a)
    (hQ : ∀ t, (Q t).totalDegree ≤ b) : (bind₁ Q P).totalDegree ≤ a * b := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (Q i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i * b :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i))
    _ = (s.sum fun _ e => e) * b := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ a * b := Nat.mul_le_mul_right _ ((le_totalDegree hs).trans hP)

/-- The polynomial carried by a wire, given polynomials for the earlier gates. -/
noncomputable def wirePoly {F : Type*} [Field F] {n g : ℕ} (Q : Fin g → MvPolynomial (Fin n) F) :
    Wire n g → MvPolynomial (Fin n) F
  | .input i => X i
  | .const b => C (toF b)
  | .gate j => Q j

lemma wirePoly_deg {F : Type*} [Field F] {n g : ℕ} (Q : Fin g → MvPolynomial (Fin n) F)
    (dv : Fin g → ℕ) (B : ℕ) (hQ : ∀ j, (Q j).totalDegree ≤ B ^ dv j) (w : Wire n g) :
    (wirePoly Q w).totalDegree ≤ B ^ w.depth dv := by
  cases w with
  | input i => simp [wirePoly, Wire.depth, totalDegree_X]
  | const b => simp [wirePoly, Wire.depth]
  | gate j => exact hQ j

lemma wirePoly_eval {F : Type*} [Field F] {n g : ℕ} (Q : Fin g → MvPolynomial (Fin n) F)
    (vals : Cube n → Fin g → Bool) (E : Finset (Cube n))
    (hQ : ∀ j x, x ∉ E → evalAt (Q j) x = toF (vals x j)) (w : Wire n g) (x : Cube n)
    (hx : x ∉ E) : evalAt (wirePoly Q w) x = toF (w.eval x (vals x)) := by
  cases w with
  | input i => simp [wirePoly, Wire.eval, evalAt]
  | const b => simp [wirePoly, Wire.eval, evalAt]
  | gate j => exact hQ j x hx

/-- The degree part of Lemma 2 for one circuit and one parameter `l`. -/
theorem circuit_core {F : Type*} [Field F] {K : Type*} (op : K → Operation) (flag : K → Bool)
    (lam l : ℕ) (heasy : ∀ κ, flag κ = false → IsFEasy F lam (op κ))
    (hnear : ∀ κ, flag κ = true → IsNearlyFEasy F lam (op κ))
    {n : ℕ} {ι : Type*} (Cc : Circuit K n ι) :
    ∃ E : Finset (Cube n), E.card * 2 ^ l ≤ Cc.countFlag flag * 2 ^ n ∧
      ∀ i, ∃ Q : MvPolynomial (Fin n) F, Q.totalDegree ≤ (max lam 1 * max l 1) ^ Cc.depth ∧
        ∀ x, x ∉ E → evalAt Q x = toF (Cc.eval op x i) := by
  classical
  set B := max lam 1 * max l 1 with hB
  have hB1 : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hlamB : lam ≤ B :=
    (le_max_left lam 1).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hlB : lam * l ≤ B := Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)
  let gsrc : ∀ j : Fin Cc.size, Fin (Cc.gate j).arity → Cube n → Bool := fun j t x =>
    ((Cc.gate j).src t).eval x (Cc.prefixVals op x j.val (le_of_lt j.isLt))
  have hE : ∀ j : Fin Cc.size, ∃ (Ej : Finset (Cube n))
      (P : MvPolynomial (Fin (Cc.gate j).arity) F),
      (flag (Cc.gate j).kind = true → Ej.card * 2 ^ l ≤ 2 ^ n) ∧
      (flag (Cc.gate j).kind = false → Ej = ∅) ∧ P.totalDegree ≤ B ∧
      ∀ x, x ∉ Ej → eval (fun t => toF (gsrc j t x)) P =
        toF (op (Cc.gate j).kind (Cc.gate j).arity (fun t => gsrc j t x)) := by
    intro j
    cases hf : flag (Cc.gate j).kind
    · obtain ⟨P, hP, hPe⟩ := heasy _ hf (Cc.gate j).arity
      exact ⟨∅, P, fun h => absurd h (by simp), fun _ => rfl, hP.trans hlamB, fun x _ => hPe _⟩
    · obtain ⟨Ej, P, hc, hP, hPe⟩ := hnear _ hf n (Cc.gate j).arity (gsrc j) l
      exact ⟨Ej, P, fun _ => hc, fun h => absurd h (by simp), hP.trans hlB, hPe⟩
  choose Ej P hEc hE0 hPd hPe using hE
  set E := Finset.univ.biUnion Ej with hEdef
  have hmem : ∀ x j, x ∉ E → x ∉ Ej j := by
    intro x j hx hj
    exact hx (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hj⟩)
  have key : ∀ k (hk : k ≤ Cc.size), ∀ j : Fin k, ∃ Q : MvPolynomial (Fin n) F,
      Q.totalDegree ≤ B ^ Cc.prefixDepths k hk j ∧
      ∀ x, x ∉ E → evalAt Q x = toF (Cc.prefixVals op x k hk j) := by
    intro k
    induction k with
    | zero => intro _ j; exact j.elim0
    | succ k ih =>
      intro hk j
      have hk' : k ≤ Cc.size := Nat.le_of_succ_le hk
      choose Q hQd hQe using ih hk'
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · let jj : Fin Cc.size := ⟨k, hk⟩
        let W : Fin (Cc.gate jj).arity → MvPolynomial (Fin n) F :=
          fun t => wirePoly Q ((Cc.gate jj).src t)
        refine ⟨bind₁ W (P jj), ?_, fun x hx => ?_⟩
        · simp only [Circuit.prefixDepths, Fin.snoc_last]
          refine (totalDegree_bind₁_le' _ _ B _ (hPd jj) (fun t =>
            (wirePoly_deg Q _ B hQd _).trans (Nat.pow_le_pow_right hB1
              (Finset.le_sup (f := fun t => ((Cc.gate jj).src t).depth
                (Cc.prefixDepths k hk')) (Finset.mem_univ t))))).trans ?_
          rw [pow_add, pow_one]
        · simp only [Circuit.prefixVals, Fin.snoc_last]
          rw [evalAt, eval_bind₁']
          have hW : ∀ t, eval (fun i => toF (x i)) (W t) = toF (gsrc jj t x) := fun t =>
            wirePoly_eval Q (fun y => Cc.prefixVals op y k hk') E hQe _ x hx
          simp only [hW]
          exact hPe jj x (hmem x jj hx)
      · refine ⟨Q j', ?_, fun x hx => ?_⟩
        · simp only [Circuit.prefixDepths, Fin.snoc_castSucc]; exact hQd j'
        · simp only [Circuit.prefixVals, Fin.snoc_castSucc]; exact hQe j' x hx
  refine ⟨E, ?_, fun i => ?_⟩
  · calc E.card * 2 ^ l ≤ (∑ j, (Ej j).card) * 2 ^ l :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ j, (Ej j).card * 2 ^ l := Finset.sum_mul _ _ _
      _ ≤ ∑ j, (if flag (Cc.gate j).kind = true then 2 ^ n else 0) :=
          Finset.sum_le_sum fun j _ => by
            split_ifs with h
            · exact hEc j h
            · rw [hE0 j (by simpa using h)]; simp
      _ = Cc.countFlag flag * 2 ^ n := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
          rfl
  · choose Qs hQsd hQse using key Cc.size le_rfl
    refine ⟨wirePoly Qs (Cc.out i), ?_, fun x hx => ?_⟩
    · refine (wirePoly_deg Qs _ B hQsd _).trans (Nat.pow_le_pow_right hB1 ?_)
      cases h : Cc.out i with
      | input _ => simp [Wire.depth]
      | const _ => simp [Wire.depth]
      | gate j => exact Finset.le_sup (f := Cc.gateDepth) (Finset.mem_univ j)
    · exact wirePoly_eval Qs (fun y => Cc.prefixVals op y Cc.size le_rfl) E hQse _ x hx


open Asymptotics Filter Topology

lemma tendsto_natpow {γ : ℝ} (hγ : 0 < γ) : Tendsto (fun n : ℕ => (n : ℝ) ^ γ) atTop atTop :=
  (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop

lemma const_isLittleO (a : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (fun _ : ℕ => a) =o[atTop] fun n : ℕ => (n : ℝ) ^ γ :=
  (isLittleO_const_left).2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_natpow hγ)))

lemma natpow_isLittleO {β α : ℝ} (_hβ : 0 ≤ β) (hαβ : β < α) :
    (fun n : ℕ => (n : ℝ) ^ β) =o[atTop] fun n : ℕ => (n : ℝ) ^ α := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [(tendsto_natpow (sub_pos.2 hαβ)).eventually_ge_atTop (1 / c),
    eventually_gt_atTop 0] with n h1 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)]
  have hsplit : (n : ℝ) ^ α = (n : ℝ) ^ β * (n : ℝ) ^ (α - β) := by
    rw [← Real.rpow_add hn']; congr 1; ring
  rw [hsplit]
  have h2 := (div_le_iff₀ hc).1 h1
  have hb : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg hn'.le _
  nlinarith

/-- Lemma 2, with the nearly-easy gate count bounded by `2^{r(n)}`. -/
theorem lemma2_gen (F : Type*) [Field F] {K : Type*} (op : K → Operation) (flag : K → Bool)
    (lam : ℕ) (heasy : ∀ κ, flag κ = false → IsFEasy F lam (op κ))
    (hnear : ∀ κ, flag κ = true → IsNearlyFEasy F lam (op κ))
    (k : ℕ) (hk : 1 ≤ k) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (C : ∀ n, Circuit K n (ι n)) (hdepth : ∀ n, (C n).depth ≤ k)
    (r : ℕ → ℝ) (hr : r =o[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))))
    (hcount : ∀ n, ((C n).countFlag flag : ℝ) ≤ (2 : ℝ) ^ (r n)) :
    ∃ (E : ∀ n, Finset (Cube n)) (d : ℕ → ℝ),
      (fun n => ((E n).card : ℝ)) =o[atTop] (fun n : ℕ => (2 : ℝ) ^ n) ∧
      d =o[atTop] (fun n : ℕ => Real.sqrt n) ∧
      ∀ n (i : ι n), (degOff (E n) (fun x => (toF ((C n).eval op x i) : F)) : ℝ) ≤ d n := by
  set α : ℝ := 1 / (2 * (k : ℝ)) with hα
  set β : ℝ := 1 / (4 * (k : ℝ)) with hβdef
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hβ : 0 < β := by positivity
  have hβα : β < α := by
    rw [hα, hβdef]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  let l : ℕ → ℕ := fun n => ⌈max (r n) 0 + (n : ℝ) ^ β⌉₊
  have hcore := fun n => circuit_core (F := F) op flag lam (l n) heasy hnear (C n)
  choose E hEc hQ using hcore
  refine ⟨E, fun n => (((max lam 1 * max (l n) 1) ^ k : ℕ) : ℝ), ?_, ?_, ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    filter_upwards [(tendsto_natpow hβ).eventually_ge_atTop (-Real.logb 2 c)] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : ((E n).card : ℝ) * 2 ^ (l n) ≤ (C n).countFlag flag * 2 ^ n := by
      exact_mod_cast hEc n
    have hl : r n + (n : ℝ) ^ β ≤ (l n : ℝ) := by
      have h := Nat.le_ceil (max (r n) 0 + (n : ℝ) ^ β)
      have := le_max_left (r n) 0
      simp only [l]
      linarith
    have h3 : (2 : ℝ) ^ (r n) ≤ (2 : ℝ) ^ (l n) * c := by
      have : (2 : ℝ) ^ (r n) ≤ (2 : ℝ) ^ ((l n : ℝ) + Real.logb 2 c) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rwa [Real.rpow_add (by norm_num), Real.rpow_natCast,
        Real.rpow_logb (by norm_num) (by norm_num) hc] at this
    have h2l : (0 : ℝ) < 2 ^ (l n) := by positivity
    have h4 : ((E n).card : ℝ) * 2 ^ (l n) ≤ (c * 2 ^ n) * 2 ^ (l n) :=
      calc ((E n).card : ℝ) * 2 ^ (l n) ≤ (C n).countFlag flag * 2 ^ n := h1
        _ ≤ 2 ^ (r n) * 2 ^ n := mul_le_mul_of_nonneg_right (hcount n) (by positivity)
        _ ≤ (2 ^ (l n) * c) * 2 ^ n := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (c * 2 ^ n) * 2 ^ (l n) := by ring
    exact le_of_mul_le_mul_right h4 h2l
  · have hf : (fun n : ℕ => ((max lam 1 : ℕ) : ℝ) * max (l n : ℝ) 1) =o[atTop]
        fun n : ℕ => (n : ℝ) ^ α := by
      have hh : (fun n : ℕ => ((max lam 1 : ℕ) : ℝ) * (‖r n‖ + (n : ℝ) ^ β + 2)) =o[atTop]
          fun n : ℕ => (n : ℝ) ^ α :=
        (((hr.norm_left).add (natpow_isLittleO hβ.le hβα)).add
          (const_isLittleO 2 (by positivity))).const_mul_left _
      refine IsBigO.trans_isLittleO ?_ hh
      refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
      have hnb : 0 ≤ (n : ℝ) ^ β := by positivity
      rw [one_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : (l n : ℝ) ≤ max (r n) 0 + (n : ℝ) ^ β + 1 := by
        simp only [l]
        exact (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : max (r n) 0 ≤ ‖r n‖ := by
        rw [Real.norm_eq_abs]; exact max_le (le_abs_self _) (abs_nonneg _)
      have h3 := norm_nonneg (r n)
      exact max_le (by linarith) (by linarith)
    have hpow := hf.pow (n := k) (by omega)
    refine hpow.congr' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    · simp only
      push_cast
      rfl
    · simp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), Real.sqrt_eq_rpow, hα]
      congr 1
      field_simp
  · intro n i
    obtain ⟨Q, hQd, hQe⟩ := hQ n i
    have hB1 : 1 ≤ max lam 1 * max (l n) 1 :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : degOff (E n) (fun x => (toF ((C n).eval op x i) : F)) ≤
        (max lam 1 * max (l n) 1) ^ k :=
      Nat.sInf_le ⟨Q, hQd.trans (Nat.pow_le_pow_right hB1 (hdepth n)), hQe⟩
    show ((degOff (E n) (fun x => (toF ((C n).eval op x i) : F)) : ℕ) : ℝ) ≤
      (((max lam 1 * max (l n) 1) ^ k : ℕ) : ℝ)
    exact_mod_cast this

end SmolenskyAC

open Asymptotics Filter SmolenskyAC in
theorem solution (F : Type*) [Field F] {K : Type*} (op : K → Operation) (flag : K → Bool)
    (lam : ℕ) (heasy : ∀ κ, flag κ = false → IsFEasy F lam (op κ))
    (hnear : ∀ κ, flag κ = true → IsNearlyFEasy F lam (op κ))
    (k : ℕ) (hk : 1 ≤ k) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (C : ∀ n, Circuit K n (ι n)) (hdepth : ∀ n, (C n).depth ≤ k)
    (r : ℕ → ℝ) (hr : r =o[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))))
    (hcount : ∀ n, ((C n).countFlag flag : ℝ) ≤ (2 : ℝ) ^ (r n)) :
    ∃ (E : ∀ n, Finset (Cube n)) (d : ℕ → ℝ),
      (fun n => ((E n).card : ℝ)) =o[atTop] (fun n : ℕ => (2 : ℝ) ^ n) ∧
      d =o[atTop] (fun n : ℕ => Real.sqrt n) ∧
      ∀ n (i : ι n), (degOff (E n) (fun x => (toF ((C n).eval op x i) : F)) : ℝ) ≤ d n :=
  lemma2_gen F op flag lam heasy hnear k hk C hdepth r hr hcount

#print axioms solution
