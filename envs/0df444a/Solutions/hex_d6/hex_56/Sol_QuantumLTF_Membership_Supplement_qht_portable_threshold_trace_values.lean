-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_portable_threshold_trace_values
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T13:21:19.560058+00:00
-- url     : https://prove2.me/submissions/c864486b-453f-4150-8ae8-209a7a63f488

import Definitions.hex_25.hex_3d.Def_Section5Verified_HermitePortableTrace
import Mathlib
import Definitions.hex_b4.hex_92.Def_Section5Verified_HermiteProposalProfile
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic

set_option linter.all false


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
open scoped Nat
set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem clip_bounds (a b x : ℤ) (hab : a ≤ b) :
    a ≤ clip a b x ∧ clip a b x ≤ b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem threshold_range (K q p : ℕ) (C : Constants) (k j : ℕ) :
    threshold K q p C k j < 2^p := by
  have H : 0 < scale p := by unfold scale; positivity
  have hz : 0 ≤ scale p-1 := by omega
  have h := clip_bounds 0 (scale p-1) ((scale p+raw K q p C k j)/2) hz
  have hlt : clip 0 (scale p-1) ((scale p+raw K q p C k j)/2) < scale p := by omega
  have Hnat : (scale p).toNat = 2^p := by
    have H' : scale p = ((2^p:ℕ):ℤ) := by unfold scale; push_cast; rfl
    rw [H',Int.toNat_natCast]
  unfold threshold
  rw [← Hnat]
  exact (Int.toNat_lt_toNat H).2 hlt

theorem scale_pos (p : ℕ) : 0 < scale p := by unfold scale; positivity

theorem decoded_encode_error (p : ℕ) (x : ℝ) :
    decode p (encode p x) ≤ x ∧ x-decode p (encode p x) < (scale p:ℝ)⁻¹ := by
  have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  let Q : ℝ := scale p
  let z : ℤ := encode p x
  have hl : (z:ℝ) ≤ Q*x := Int.floor_le _
  have hu : Q*x < (z:ℝ)+1 := Int.lt_floor_add_one _
  change (z:ℝ)/Q ≤ x ∧ x-(z:ℝ)/Q < Q⁻¹
  constructor
  · exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hl)
  · rw [← one_div]
    apply (lt_div_iff₀ hp).mpr
    calc
      _ = Q*x-z := by
        have hQ : Q ≠ 0 := hp.ne'
        rw [sub_mul,div_mul_cancel₀ _ hQ,mul_comm x Q]
      _ < 1 := by linarith

theorem decode_multiply_round (p : ℕ) (a b : ℤ) :
    decode p (multiply p a b) = decode p (encode p (decode p a*decode p b)) := by
  have hp := scale_pos p
  have hp' : (0:ℝ) < scale p := by exact_mod_cast hp
  unfold multiply encode decode
  congr 1
  have E : (scale p:ℝ)*((a:ℝ)/(scale p:ℝ)*((b:ℝ)/(scale p:ℝ))) =
      ((a*b:ℤ):ℝ)/(scale p:ℝ) := by
    push_cast
    field_simp [hp'.ne']
    <;> ring
  rw [E,Int.floor_div_cast_of_nonneg hp.le,Int.floor_intCast]

theorem decode_ratio_round (p : ℕ) (a b : ℤ) (hb : 0 < b) :
    decode p (ratio p a b) = decode p (encode p (decode p a/decode p b)) := by
  have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  unfold ratio encode decode
  congr 1
  have E : (scale p:ℝ)*((a:ℝ)/(scale p:ℝ)/((b:ℝ)/(scale p:ℝ))) =
      ((a*scale p:ℤ):ℝ)/(b:ℝ) := by
    push_cast
    field_simp [hp.ne',hb'.ne']
    <;> ring
  rw [E,Int.floor_div_cast_of_nonneg hb.le,Int.floor_intCast]

theorem decode_div_const_round (p : ℕ) (a b : ℤ) (hb : 0 < b) :
    decode p (a/b) = decode p (encode p (decode p a/(b:ℝ))) := by
  have hp : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  unfold encode decode
  congr 1
  have E : (scale p:ℝ)*((a:ℝ)/(scale p:ℝ)/(b:ℝ)) = (a:ℝ)/(b:ℝ) := by
    field_simp [hp.ne',hb'.ne']
  rw [E,Int.floor_div_cast_of_nonneg hb.le,Int.floor_intCast]

theorem decode_sqrt_error (p : ℕ) (a : ℤ) (ha : 0 ≤ a) :
    decode p (squareRoot p a) ≤ Real.sqrt (decode p a) ∧
      Real.sqrt (decode p a)-decode p (squareRoot p a) < (scale p:ℝ)⁻¹ := by
  let Q : ℝ := scale p
  let N := a.toNat*(scale p).toNat
  let f := Nat.sqrt N
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast scale_pos p
  have hA : (0:ℝ) ≤ a := by exact_mod_cast ha
  have castA : (a.toNat:ℝ) = (a:ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha
  have castQ : ((scale p).toNat:ℝ) = Q := by
    dsimp [Q]
    exact_mod_cast Int.toNat_of_nonneg (scale_pos p).le
  have hN : (N:ℝ) = (a:ℝ)*Q := by dsimp only [N]; rw [Nat.cast_mul,castA,castQ]
  have h₀ : (f:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast (show f^2 ≤ N from Nat.sqrt_le' N)
  have h₁ : (N:ℝ) < ((f:ℝ)+1)^2 := by exact_mod_cast
    (show N < (f+1)^2 from Nat.lt_succ_sqrt' N)
  have H : (Real.sqrt ((a:ℝ)/Q)*Q)^2 = (N:ℝ) := by
    rw [mul_pow,Real.sq_sqrt (by positivity),hN]
    field_simp [hQ.ne']
  have F : (f:ℝ) ≤ Real.sqrt ((a:ℝ)/Q)*Q :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp (h₀.trans_eq H.symm)
  have G : Real.sqrt ((a:ℝ)/Q)*Q < (f:ℝ)+1 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp (H.trans_lt h₁)
  change (f:ℝ)/Q ≤ Real.sqrt ((a:ℝ)/Q) ∧ Real.sqrt ((a:ℝ)/Q)-(f:ℝ)/Q < Q⁻¹
  refine ⟨(div_le_iff₀ hQ).mpr F,?_⟩
  rw [← one_div]
  apply (lt_div_iff₀ hQ).mpr
  calc
    _ = Real.sqrt ((a:ℝ)/Q)*Q-f := by field_simp [hQ.ne']
    _ < 1 := by linarith

theorem threshold_value_error (K q p : ℕ) (C : Constants) (k j : ℕ)
    (hp : 2 ≤ p) (x : ℝ) (hx : |x| ≤ 1/2)
    (hApprox : |decode p (raw K q p C k j)-x| ≤ 1/4) :
    |2*(threshold K q p C k j:ℝ)/(scale p:ℝ)-1-x| ≤
      |decode p (raw K q p C k j)-x|+2/(scale p:ℝ) := by
  let Q : ℤ := scale p
  let A : ℤ := raw K q p C k j
  let b : ℤ := (Q+A)/2
  have hQ : 4 ≤ Q := by
    change (2:ℤ)^2 ≤ (2:ℤ)^p
    exact pow_le_pow_right₀ (by norm_num) hp
  have hQ' : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hD₀ : (-3/4:ℝ) ≤ decode p A := by
    have H := (abs_le.mp hApprox).1
    have Hv := (abs_le.mp hx).1
    linarith
  have hD₁ : decode p A ≤ (3/4:ℝ) := by
    have H := (abs_le.mp hApprox).2
    have Hv := (abs_le.mp hx).2
    linarith
  change (-3/4:ℝ) ≤ (A:ℝ)/(Q:ℝ) at hD₀
  change (A:ℝ)/(Q:ℝ) ≤ (3/4:ℝ) at hD₁
  rw [le_div_iff₀ hQ'] at hD₀
  rw [div_le_iff₀ hQ'] at hD₁
  have h₀ : 0 ≤ Q+A := by exact_mod_cast (show (0:ℝ) ≤ (Q:ℝ)+(A:ℝ) by linarith)
  have h₁ : Q+A < 2*Q := by exact_mod_cast (show (Q:ℝ)+(A:ℝ) < 2*(Q:ℝ) by linarith)
  have hb₀ : 0 ≤ b := by dsimp [b]; omega
  have hb₁ : b ≤ Q-1 := by dsimp [b]; omega
  have e : (threshold K q p C k j:ℝ) = (b:ℝ) := by
    change ((clip 0 (Q-1) b).toNat:ℝ) = (b:ℝ)
    rw [show clip 0 (Q-1) b = b from by simp [clip,min_eq_right hb₁,max_eq_right hb₀]]
    exact_mod_cast Int.toNat_of_nonneg hb₀
  have hr₀ : (b:ℝ)*2 ≤ (Q:ℝ)+(A:ℝ) := by
    exact_mod_cast (show b*2 ≤ Q+A by dsimp [b]; omega)
  have hr₁ : (Q:ℝ)+(A:ℝ) < (b:ℝ)*2+2 := by
    exact_mod_cast (show Q+A < b*2+2 by dsimp [b]; omega)
  rw [e]
  change |2*(b:ℝ)/(Q:ℝ)-1-x| ≤ |(A:ℝ)/(Q:ℝ)-x|+2/(Q:ℝ)
  have H : 2*(b:ℝ)/(Q:ℝ)-1-x =
      (2*(b:ℝ)-(Q:ℝ)-(A:ℝ))/(Q:ℝ)+((A:ℝ)/(Q:ℝ)-x) := by
    field_simp [hQ'.ne']
    <;> ring
  rw [H]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos hQ']
  have HH : |2*(b:ℝ)-(Q:ℝ)-(A:ℝ)| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have F := div_le_div_of_nonneg_right HH hQ'.le
  linarith

end HermiteIntegerEvaluator

namespace HermiteArithmeticTrace
theorem widthThreshold_correct (q w k : ℕ) :
    widthThreshold q w ≤ k ↔ w ≤ (q+(k+1).log2)/2+2 := by
  let l := (k+1).log2
  have H (s : ℕ) : s ≤ l ↔ 2^s ≤ k+1 := by
    unfold l
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)
  have E : widthThreshold q w ≤ k ↔ (2^(2*(w-2)-q):ℕ) ≤ k+1 := by
    unfold widthThreshold
    omega
  rw [E,← H]
  change 2*(w-2)-q ≤ l ↔ w ≤ (q+l)/2+2
  omega

end HermiteArithmeticTrace



set_option autoImplicit false

namespace Section5Verified.HermiteArithmetic

theorem Operation.fits_of_inputs (op : Operation) (u : ℕ → ℤ) (m H : ℕ)
    (hH : H*H+2*H+1 < 2^m) (hDom : op.domain u)
    (hSize : ∀ a ∈ op.inputs u, a.natAbs ≤ H) : op.fits m u := by
  cases op with
  | constant a =>
    exact (hSize a (by simp [Operation.inputs])).trans_lt (by omega)
  | neg a => trivial
  | add a b =>
    have ha := hSize (u a) (by simp [Operation.inputs])
    have hb := hSize (u b) (by simp [Operation.inputs])
    change (u a).natAbs+(u b).natAbs < 2^m
    omega
  | mul a b =>
    have ha := hSize (u a) (by simp [Operation.inputs])
    have hb := hSize (u b) (by simp [Operation.inputs])
    exact (Nat.mul_le_mul ha hb).trans_lt (by omega)
  | div a b =>
    have ha := hSize (u a) (by simp [Operation.inputs])
    have hb := hSize (u b) (by simp [Operation.inputs])
    exact ⟨hDom,by omega,by omega⟩
  | sqrt a => exact hDom
  | select a b c => trivial

theorem safe_of_prefix_inputs (m H : ℕ) (u : ℕ → ℤ) (code : List Instruction)
    (hH : H*H+2*H+1 < 2^m)
    (hTrace : ∀ i : Fin code.length,
      let regs := run u (code.take i.val)
      (code.get i).op.domain regs ∧ ∀ a ∈ (code.get i).op.inputs regs, a.natAbs ≤ H) :
    safe m u code := by
  induction code generalizing u with
  | nil => trivial
  | cons op code ih =>
    refine ⟨?_,ih (op.step u) ?_⟩
    · have h := hTrace ⟨0,by simp⟩
      exact op.op.fits_of_inputs u m H hH h.1 h.2
    · intro i
      exact hTrace ⟨i.val+1,by simpa using Nat.succ_lt_succ i.isLt⟩

theorem power_word_margin (p : ℕ) : (2^p:ℕ)*(2^p)+2*2^p+1 < 2^((p+2)*2) := by
  have H : 1 ≤ (2^p:ℕ) := one_le_pow₀ (by decide)
  have G : 1 ≤ (2^p:ℕ)*(2^p:ℕ) := Nat.mul_pos H H
  rw [pow_mul,pow_add]
  norm_num
  nlinarith [Nat.mul_le_mul_left (2^p:ℕ) H]

end Section5Verified.HermiteArithmetic


open Section5Verified.HermiteArithmetic
set_option autoImplicit false

namespace HermiteArithmeticTrace

theorem run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := List.foldl_append

theorem safe_append (m : ℕ) (u : ℕ → ℤ) (a b : List Instruction)
    (ha : safe m u a) (hb : safe m (run u a) b) : safe m u (a++b) := by
  induction a generalizing u with
  | nil => exact hb
  | cons i is ih => exact ⟨ha.1,ih (i.step u) ha.2 hb⟩

/-- An arithmetic fragment returns a register, preserves earlier registers and
extends a safe integer trace with its specified result. -/
def Satisfies {m : ℕ} (e : Emitter m ℕ)
    (P : ℕ → (ℕ → ℤ) → Prop) (F : (ℕ → ℤ) → ℤ) : Prop :=
  ∀ s initial, let before := run initial s.code
    P s.next before → safe m initial s.code →
    let result := e s
    let after := run initial result.2.code
    s.next ≤ result.2.next ∧ result.1 < result.2.next ∧
      safe m initial result.2.code ∧ after result.1 = F before ∧
      ∀ j < s.next, after j = before j

theorem Satisfies.emit {m : ℕ} (op : Operation) :
    Satisfies (emit (m := m) op) (fun _ u => op.fits m u) (fun u => op.eval u) := by
  intro s initial before hp hs result after
  have E : after = Instruction.step before ⟨op,s.next⟩ := by
    change run initial (s.code ++ [⟨op,s.next⟩]) = _
    rw [run_append]
    rfl
  change s.next ≤ s.next+1 ∧ s.next < s.next+1 ∧
    safe m initial (s.code++[⟨op,s.next⟩]) ∧ after s.next = _ ∧ _
  rw [E]
  refine ⟨by omega,by omega,safe_append m initial s.code [⟨op,s.next⟩] hs ⟨hp,trivial⟩,?_,?_⟩
  · exact Function.update_self ..
  · intro j hj
    exact Function.update_of_ne (Nat.ne_of_lt hj) _ _

theorem Satisfies.weaken {m : ℕ} {e : Emitter m ℕ}
    {P Q : ℕ → (ℕ → ℤ) → Prop} {F : (ℕ → ℤ) → ℤ}
    (h : Satisfies e P F) (hp : ∀ n u, Q n u → P n u) : Satisfies e Q F :=
  fun s initial H hsafe => h s initial (hp _ _ H) hsafe

/-- Composition allows the second stage to use the result of the first along
with any previously live registers. -/
theorem Satisfies.bind {m : ℕ} {e : Emitter m ℕ} {f : ℕ → Emitter m ℕ}
    {P Q : ℕ → (ℕ → ℤ) → Prop} {R : ℕ → ℕ → (ℕ → ℤ) → Prop}
    {F : (ℕ → ℤ) → ℤ} {G : ℕ → (ℕ → ℤ) → ℤ} {H : (ℕ → ℤ) → ℤ}
    (he : Satisfies e P F) (hf : ∀ i, Satisfies (f i) (R i) (G i))
    (hP : ∀ n u, Q n u → P n u)
    (hG : ∀ n u v i n', Q n u → n ≤ n' → i < n' →
      v i = F u → (∀ j < n, v j = u j) → R i n' v ∧ G i v = H u) :
    Satisfies (e >>= f) Q H := by
  intro s initial before hQ hs
  let V := e s
  let mid := run initial V.2.code
  have E := he s initial (hP s.next before hQ) hs
  have J := hG s.next before mid V.1 V.2.next hQ E.1 E.2.1 E.2.2.2.1 E.2.2.2.2
  have I := hf V.1 V.2 initial J.1 E.2.2.1
  let W := f V.1 V.2
  change s.next ≤ W.2.next ∧ W.1 < W.2.next ∧ safe m initial W.2.code ∧ _ ∧ _
  exact ⟨E.1.trans I.1,I.2.1,I.2.2.1,I.2.2.2.1.trans J.2,
    fun j hj => (I.2.2.2.2 j (hj.trans_le E.1)).trans (E.2.2.2.2 j hj)⟩

theorem Satisfies.product {m : ℕ} (scale a b : ℕ) :
    Satisfies (product (m := m) scale a b)
      (fun n u => scale < n ∧ 0 < u scale ∧ 2*(u scale).natAbs ≤ 2^m ∧
        (u a).natAbs*(u b).natAbs+1 < 2^m)
      (fun u => (u a*u b)/u scale) := by
  refine Satisfies.bind (Satisfies.emit (.mul a b)) (fun i => Satisfies.emit (.div i scale)) ?_ ?_
  · intro n u h
    change (u a).natAbs*(u b).natAbs < 2^m
    omega
  · intro n u v i n' h hn hi hOut hKeep
    have H := hKeep scale h.1
    change (0 < v scale ∧ 2*(v scale).natAbs ≤ 2^m ∧ (v i).natAbs+1 < 2^m) ∧
      v i/v scale = (u a*u b)/u scale
    rw [H]
    change v i = u a*u b at hOut
    rw [hOut,Int.natAbs_mul]
    exact ⟨⟨h.2.1,h.2.2.1,h.2.2.2⟩,rfl⟩

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic

set_option autoImplicit false

namespace HermiteArithmeticTrace

def Appends {m : ℕ} {α : Type} (e : Emitter m α) : Prop :=
  ∀ s, let T := e ⟨s.next, []⟩
    e s = (T.1, ⟨T.2.next,s.code++T.2.code⟩)

theorem Appends.emit {m : ℕ} (op : Operation) : Appends (emit (m := m) op) := by
  intro s
  rfl

theorem Appends.pure {m : ℕ} {α : Type} (a : α) : Appends (pure a : Emitter m α) := by
  intro s
  change (a,s) = (a,Build.mk s.next (s.code ++ []))
  simp

theorem Appends.bind {m : ℕ} {α β : Type} {a : Emitter m α} {b : α → Emitter m β}
    (ha : Appends a) (hb : ∀ i, Appends (b i)) : Appends (a >>= b) := by
  intro s
  let T := a ⟨s.next,[]⟩
  let U := b T.1 ⟨T.2.next,[]⟩
  have E : a s = (T.1,⟨T.2.next,s.code++T.2.code⟩) := ha s
  have E₀ : b T.1 T.2 = (U.1,⟨U.2.next,T.2.code++U.2.code⟩) := hb T.1 T.2
  have E₁ : b T.1 ⟨T.2.next,s.code++T.2.code⟩ =
      (U.1,⟨U.2.next,(s.code++T.2.code)++U.2.code⟩) :=
    hb T.1 ⟨T.2.next,s.code++T.2.code⟩
  change b (a s).1 (a s).2 = ((b T.1 T.2).1,⟨(b T.1 T.2).2.next,s.code++(b T.1 T.2).2.code⟩)
  rw [E,E₀]
  change b T.1 ⟨T.2.next,s.code++T.2.code⟩ = _
  rw [E₁,List.append_assoc]

theorem Appends.run {m : ℕ} {α : Type} {e : Emitter m α}
    (he : Appends e) (s : Build m) (u : ℕ → ℤ) :
    let T := e ⟨s.next,[]⟩
    run u (e s).2.code = run (run u s.code) T.2.code := by
  intro T
  have H := he s
  change e s = (T.1,⟨T.2.next,s.code++T.2.code⟩) at H
  rw [H]
  exact run_append u _ _

theorem Appends.concat_safe {m : ℕ} {α : Type} {e : Emitter m α}
    (he : Appends e) (s : Build m) (u : ℕ → ℤ)
    (hs : safe m u s.code) (h : safe m (Section5Verified.HermiteArithmetic.run u s.code) (e ⟨s.next,[]⟩).2.code) :
    safe m u (e s).2.code := by
  have H := he s
  dsimp only at H
  rw [H]
  exact safe_append m _ _ _ hs h

theorem appends_constant {m : ℕ} (a : ℤ) : Appends (constant (m := m) a) := Appends.emit _
theorem appends_neg {m : ℕ} (a : ℕ) : Appends (neg (m := m) a) := Appends.emit _
theorem appends_add {m : ℕ} (a b : ℕ) : Appends (add (m := m) a b) := Appends.emit _
theorem appends_sub {m : ℕ} (a b : ℕ) : Appends (sub (m := m) a b) :=
  Appends.bind (appends_neg b) (appends_add a)
theorem appends_prod {m : ℕ} (a b : ℕ) : Appends (prod (m := m) a b) := Appends.emit _
theorem appends_div {m : ℕ} (a b : ℕ) : Appends (div (m := m) a b) := Appends.emit _
theorem appends_root {r : ℕ} (hr : 3 ≤ r) (a : ℕ) : Appends (root hr a) := Appends.emit _
theorem appends_select {m : ℕ} (a b c : ℕ) : Appends (chooseBySign (m := m) a b c) := Appends.emit _
theorem appends_product {m : ℕ} (s a b : ℕ) : Appends (product (m := m) s a b) :=
  Appends.bind (appends_prod a b) (fun u => appends_div u s)
theorem appends_quotient {m : ℕ} (s a b : ℕ) : Appends (quotient (m := m) s a b) :=
  Appends.bind (appends_prod a s) (fun u => appends_div u b)
theorem appends_multiplyConst {m : ℕ} (a : ℕ) (b : ℤ) : Appends (multiplyConst (m := m) a b) :=
  Appends.bind (appends_constant b) (fun u => appends_prod u a)
theorem appends_min {m : ℕ} (a b : ℕ) : Appends (min (m := m) a b) :=
  Appends.bind (appends_sub a b) (fun s => appends_select s a b)
theorem appends_max {m : ℕ} (a b : ℕ) : Appends (max (m := m) a b) :=
  Appends.bind (appends_sub a b) (fun s => appends_select s b a)
theorem appends_clip {m : ℕ} (a b c : ℕ) : Appends (clip (m := m) a b c) :=
  Appends.bind (appends_min b c) (appends_max a)

theorem appends_horner_wires {m : ℕ} (s z : ℕ) (as : List ℕ) :
    Appends (hornerFromWires (m := m) s z as) := by
  induction as with
  | nil => exact appends_constant _
  | cons a as ih =>
    exact Appends.bind ih (fun j => Appends.bind (appends_product s z j) (appends_add a))

theorem Appends.mapM {m : ℕ} {α β : Type} (e : α → Emitter m β) (h : ∀ a, Appends (e a))
    (xs : List α) : Appends (xs.mapM e) := by
  induction xs with
  | nil => exact Appends.pure []
  | cons a as ih =>
    rw [List.mapM_cons]
    exact Appends.bind (h a) (fun x => Appends.bind ih (fun xs => Appends.pure (x::xs)))

theorem appends_horner_constants {m : ℕ} (s t : ℕ) (cs : List ℤ) :
    Appends (hornerConstants (m := m) s t cs) :=
  Appends.bind (Appends.mapM constant appends_constant cs) (appends_horner_wires s t)

theorem appends_coordinates (r p : ℕ) (hr : 3 ≤ r) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) :
    Appends (profileCoordinates hr p C i) := by
  unfold profileCoordinates
  repeat first
  | exact appends_constant _
  | exact appends_div _ _
  | exact appends_prod _ _
  | exact appends_root _ _
  | exact appends_neg _
  | exact appends_quotient _ _ _
  | exact appends_clip _ _ _
  | exact appends_product _ _ _
  | exact Appends.pure _
  | apply Appends.bind
  | intro


theorem appends_profile_window {m : ℕ} (sa zero u₂ : ℕ) :
    Appends (profileWindow (m := m) sa zero u₂) := by
  unfold profileWindow
  repeat first
  | exact appends_constant _
  | exact appends_add _ _
  | exact appends_sub _ _
  | exact appends_prod _ _
  | exact appends_div _ _
  | exact appends_neg _
  | exact appends_root _ _
  | exact appends_select _ _ _
  | exact appends_product _ _ _
  | exact appends_quotient _ _ _
  | exact appends_clip _ _ _
  | exact appends_horner_constants _ _ _
  | exact appends_horner_wires _ _ _
  | exact appends_multiplyConst _ _
  | exact Appends.pure _
  | apply Appends.bind
  | intro

theorem appends_profile_low {m : ℕ} (sa zero lam u u₂ : ℕ) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) :
    Appends (profileLow (m := m) sa zero lam u u₂ C i) := by
  unfold profileLow
  repeat first
  | exact appends_constant _
  | exact appends_add _ _
  | exact appends_sub _ _
  | exact appends_prod _ _
  | exact appends_div _ _
  | exact appends_neg _
  | exact appends_root _ _
  | exact appends_select _ _ _
  | exact appends_product _ _ _
  | exact appends_quotient _ _ _
  | exact appends_clip _ _ _
  | exact appends_horner_constants _ _ _
  | exact appends_horner_wires _ _ _
  | exact appends_multiplyConst _ _
  | exact Appends.pure _
  | apply Appends.bind
  | intro

theorem appends_profile_phase {r : ℕ} (hr : 3 ≤ r) (sa two u u₂ lam : ℕ) (C : HermiteIntegerEvaluator.Constants) :
    Appends (profilePhase hr sa two u u₂ lam C) := by
  unfold profilePhase
  repeat first
  | exact appends_constant _
  | exact appends_add _ _
  | exact appends_sub _ _
  | exact appends_prod _ _
  | exact appends_div _ _
  | exact appends_neg _
  | exact appends_root _ _
  | exact appends_select _ _ _
  | exact appends_product _ _ _
  | exact appends_quotient _ _ _
  | exact appends_clip _ _ _
  | exact appends_horner_constants _ _ _
  | exact appends_horner_wires _ _ _
  | exact appends_multiplyConst _ _
  | exact Appends.pure _
  | apply Appends.bind
  | intro

theorem appends_profile_high {r : ℕ} (hr : 3 ≤ r) (sa two four θ d g : ℕ) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) :
    Appends (profileHigh hr sa two four θ d g C i) := by
  unfold profileHigh
  repeat first
  | exact appends_constant _
  | exact appends_add _ _
  | exact appends_sub _ _
  | exact appends_prod _ _
  | exact appends_div _ _
  | exact appends_neg _
  | exact appends_root _ _
  | exact appends_select _ _ _
  | exact appends_product _ _ _
  | exact appends_quotient _ _ _
  | exact appends_clip _ _ _
  | exact appends_horner_constants _ _ _
  | exact appends_horner_wires _ _ _
  | exact appends_multiplyConst _ _
  | exact Appends.pure _
  | apply Appends.bind
  | intro

theorem appends_profile_threshold {m : ℕ} (sa zero two low high window : ℕ) (i : Inputs) :
    Appends (profileThreshold (m := m) sa zero two low high window i) := by
  unfold profileThreshold
  repeat first
  | exact appends_constant _
  | exact appends_add _ _
  | exact appends_sub _ _
  | exact appends_prod _ _
  | exact appends_div _ _
  | exact appends_neg _
  | exact appends_root _ _
  | exact appends_select _ _ _
  | exact appends_product _ _ _
  | exact appends_quotient _ _ _
  | exact appends_clip _ _ _
  | exact appends_horner_constants _ _ _
  | exact appends_horner_wires _ _ _
  | exact appends_multiplyConst _ _
  | exact Appends.pure _
  | apply Appends.bind
  | intro

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic

set_option autoImplicit false

namespace HermiteArithmeticTrace

abbrev LiveValues := ℕ → ℤ

/-- A fragment can return a tuple or a list of register addresses. Its postcondition
identifies the live registers and integer values available to the following fragment. -/
def Verifies {m : ℕ} {α : Type} (e : Emitter m α)
    (Q : ℕ → LiveValues → Prop)
    (R : ℕ → LiveValues → α → ℕ → LiveValues → Prop) : Prop :=
  ∀ s initial, let before := run initial s.code
    Q s.next before → safe m initial s.code →
    let T := e s
    let after := run initial T.2.code
    s.next ≤ T.2.next ∧ safe m initial T.2.code ∧ R s.next before T.1 T.2.next after ∧
      ∀ i < s.next, after i = before i

theorem Verifies.of_satisfies {m : ℕ} {e : Emitter m ℕ}
    {Q : ℕ → LiveValues → Prop} {F : LiveValues → ℤ} (h : Satisfies e Q F) :
    Verifies e Q (fun _ before addr n after => addr < n ∧ after addr = F before) := by
  intro s initial before hQ hs
  have H := h s initial hQ hs
  exact ⟨H.1,H.2.2.1,⟨H.2.1,H.2.2.2.1⟩,H.2.2.2.2⟩

theorem Verifies.satisfies {m : ℕ} {e : Emitter m ℕ}
    {Q : ℕ → LiveValues → Prop} {F : LiveValues → ℤ}
    (h : Verifies e Q (fun _ before addr n after => addr < n ∧ after addr = F before)) :
    Satisfies e Q F := by
  intro s initial before hQ hs
  have H := h s initial hQ hs
  exact ⟨H.1,H.2.2.1.1,H.2.1,H.2.2.1.2,H.2.2.2⟩

theorem Verifies.pure {m : ℕ} {α : Type} (a : α) (Q : ℕ → LiveValues → Prop) :
    Verifies (pure a : Emitter m α) Q (fun _ _ x _ _ => x = a) :=
  fun _ _ _ hs => ⟨le_rfl,hs,rfl,fun _ _ => rfl⟩

theorem Verifies.consequence {m : ℕ} {α : Type} {e : Emitter m α}
    {P Q : ℕ → LiveValues → Prop}
    {R S : ℕ → LiveValues → α → ℕ → LiveValues → Prop}
    (h : Verifies e P R) (hP : ∀ n u, Q n u → P n u)
    (hR : ∀ n u a n' v, Q n u → R n u a n' v → S n u a n' v) :
    Verifies e Q S := by
  intro s initial before hQ hs
  have H := h s initial (hP _ _ hQ) hs
  exact ⟨H.1,H.2.1,hR _ _ _ _ _ hQ H.2.2.1,H.2.2.2⟩

theorem Verifies.bind {m : ℕ} {α β : Type} {a : Emitter m α} {b : α → Emitter m β}
    {Qa Q : ℕ → LiveValues → Prop} {Qb : α → ℕ → LiveValues → Prop}
    {Ra : ℕ → LiveValues → α → ℕ → LiveValues → Prop}
    {Rb : α → ℕ → LiveValues → β → ℕ → LiveValues → Prop}
    {R : ℕ → LiveValues → β → ℕ → LiveValues → Prop}
    (ha : Verifies a Qa Ra) (hb : ∀ x, Verifies (b x) (Qb x) (Rb x))
    (hQ : ∀ n u, Q n u → Qa n u)
    (hMid : ∀ n u x n' v, Q n u → n ≤ n' → Ra n u x n' v →
      (∀ j < n, v j = u j) → Qb x n' v)
    (hOut : ∀ n u x n' v y n'' w, Q n u → n ≤ n' → n' ≤ n'' →
      Ra n u x n' v → Rb x n' v y n'' w →
      (∀ j < n, v j = u j) → (∀ j < n', w j = v j) → R n u y n'' w) :
    Verifies (a >>= b) Q R := by
  intro s initial before hs hsafe
  let Ta := a s
  let mid := run initial Ta.2.code
  let Tb := b Ta.1 Ta.2
  let after := run initial Tb.2.code
  have H := ha s initial (hQ _ _ hs) hsafe
  have J := hb Ta.1 Ta.2 initial
    (hMid s.next before Ta.1 Ta.2.next mid hs H.1 H.2.2.1 H.2.2.2) H.2.1
  change s.next ≤ Tb.2.next ∧ safe m initial Tb.2.code ∧
    R s.next before Tb.1 Tb.2.next after ∧ _
  refine ⟨H.1.trans J.1,J.2.1,?_,?_⟩
  · exact hOut s.next before Ta.1 Ta.2.next mid Tb.1 Tb.2.next after hs
      H.1 J.1 H.2.2.1 J.2.2.1 H.2.2.2 J.2.2.2
  · intro j hj
    exact (J.2.2.2 j (hj.trans_le H.1)).trans (H.2.2.2 j hj)

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.all false

namespace HermiteArithmeticTrace

theorem run_preserves_register {xs : List Instruction} {u : LiveValues} {j : ℕ}
    (h : ∀ i ∈ xs, j ≠ i.dst) : run u xs j = u j := by
  induction xs generalizing u with
  | nil => rfl
  | cons i xs ih =>
    change run (i.step u) xs j = _
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    exact Function.update_of_ne (h i (by simp)) _ _

def Fresh {m : ℕ} {α : Type} (e : Emitter m α) : Prop :=
  ∀ s, let T := e s
    s.next ≤ T.2.next ∧
    ∃ tail : List Instruction, T.2.code = s.code++tail ∧ ∀ i ∈ tail, s.next ≤ i.dst

theorem Fresh.emit {m : ℕ} (a : Operation) : Fresh (emit (m := m) a) := by
  intro s
  refine ⟨by change s.next ≤ s.next+1; omega, [⟨a,s.next⟩], rfl, ?_⟩
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  exact le_rfl

theorem Fresh.pure {m : ℕ} {α : Type} (a : α) : Fresh (pure a : Emitter m α) := by
  intro s
  refine ⟨le_rfl,[],?_,by simp⟩
  change s.code = s.code ++ []
  simp

theorem Fresh.bind {m : ℕ} {α β : Type} {a : Emitter m α} {b : α → Emitter m β}
    (ha : Fresh a) (hb : ∀ x, Fresh (b x)) : Fresh (a >>= b) := by
  intro s
  let T := a s
  let U := b T.1 T.2
  obtain ⟨hT,L,hL,hF⟩ := ha s
  obtain ⟨hU,R,hR,hG⟩ := hb T.1 T.2
  change s.next ≤ U.2.next ∧ ∃ tail, U.2.code = s.code++tail ∧ _
  refine ⟨hT.trans hU,L++R,?_,?_⟩
  · have E1 : U.2.code = T.2.code ++ R := hR
    have E2 : T.2.code = s.code ++ L := hL
    rw [E1,E2,List.append_assoc]
  · intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact hF j h
    · exact hT.trans (hG j h)

theorem Fresh.preserves {m : ℕ} {α : Type} {e : Emitter m α}
    (h : Fresh e) (s : Build m) (u : LiveValues) (j : ℕ) (hj : j < s.next) :
    run u (e s).2.code j = run u s.code j := by
  obtain ⟨_,L,hL,hF⟩ := h s
  change (e s).2.code = s.code++L at hL
  rw [hL,run_append]
  exact run_preserves_register (fun op hop => Nat.ne_of_lt (hj.trans_le (hF op hop)))

theorem fresh_constant {m : ℕ} (a : ℤ) : Fresh (constant (m := m) a) := Fresh.emit _
theorem fresh_neg {m : ℕ} (a : ℕ) : Fresh (neg (m := m) a) := Fresh.emit _
theorem fresh_add {m : ℕ} (a b : ℕ) : Fresh (add (m := m) a b) := Fresh.emit _
theorem fresh_sub {m : ℕ} (a b : ℕ) : Fresh (sub (m := m) a b) :=
  Fresh.bind (fresh_neg b) (fresh_add a)
theorem fresh_prod {m : ℕ} (a b : ℕ) : Fresh (prod (m := m) a b) := Fresh.emit _
theorem fresh_div {m : ℕ} (a b : ℕ) : Fresh (div (m := m) a b) := Fresh.emit _
theorem fresh_root {r : ℕ} (hr : 3 ≤ r) (a : ℕ) : Fresh (root hr a) := Fresh.emit _
theorem fresh_select {m : ℕ} (a b c : ℕ) : Fresh (chooseBySign (m := m) a b c) := Fresh.emit _
theorem fresh_product {m : ℕ} (s a b : ℕ) : Fresh (product (m := m) s a b) :=
  Fresh.bind (fresh_prod a b) (fun u => fresh_div u s)
theorem fresh_quotient {m : ℕ} (s a b : ℕ) : Fresh (quotient (m := m) s a b) :=
  Fresh.bind (fresh_prod a s) (fun u => fresh_div u b)
theorem fresh_multiplyConst {m : ℕ} (a : ℕ) (b : ℤ) : Fresh (multiplyConst (m := m) a b) :=
  Fresh.bind (fresh_constant b) (fun u => fresh_prod u a)
theorem fresh_min {m : ℕ} (a b : ℕ) : Fresh (min (m := m) a b) :=
  Fresh.bind (fresh_sub a b) (fun s => fresh_select s a b)
theorem fresh_max {m : ℕ} (a b : ℕ) : Fresh (max (m := m) a b) :=
  Fresh.bind (fresh_sub a b) (fun s => fresh_select s b a)
theorem fresh_clip {m : ℕ} (a b c : ℕ) : Fresh (clip (m := m) a b c) :=
  Fresh.bind (fresh_min b c) (fresh_max a)

theorem fresh_horner_wires {m : ℕ} (s z : ℕ) (as : List ℕ) :
    Fresh (hornerFromWires (m := m) s z as) := by
  induction as with
  | nil => exact fresh_constant _
  | cons a as ih =>
    exact Fresh.bind ih (fun j => Fresh.bind (fresh_product s z j) (fresh_add a))

theorem Fresh.mapM {m : ℕ} {α β : Type} (e : α → Emitter m β) (h : ∀ a, Fresh (e a))
    (xs : List α) : Fresh (xs.mapM e) := by
  induction xs with
  | nil => exact Fresh.pure []
  | cons a as ih =>
    rw [List.mapM_cons]
    exact Fresh.bind (h a) (fun x => Fresh.bind ih (fun xs => Fresh.pure (x::xs)))

theorem fresh_horner_constants {m : ℕ} (s t : ℕ) (cs : List ℤ) :
    Fresh (hornerConstants (m := m) s t cs) :=
  Fresh.bind (Fresh.mapM constant fresh_constant cs) (fresh_horner_wires s t)

theorem fresh_coordinates (r p : ℕ) (hr : 3 ≤ r) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) :
    Fresh (profileCoordinates hr p C i) := by
  unfold profileCoordinates
  repeat first
  | exact fresh_constant _
  | exact fresh_div _ _
  | exact fresh_prod _ _
  | exact fresh_root _ _
  | exact fresh_neg _
  | exact fresh_quotient _ _ _
  | exact fresh_clip _ _ _
  | exact fresh_product _ _ _
  | exact Fresh.pure _
  | apply Fresh.bind
  | intro


theorem verifies_isolated_fragment {m : ℕ} {α : Type} (e : Emitter m α)
    (hFresh : Fresh e) (hAppend : Appends e)
    (Q : ℕ → LiveValues → Prop)
    (R : ℕ → LiveValues → α → ℕ → LiveValues → Prop)
    (h : ∀ n u, Q n u →
      let T := e ⟨n,[]⟩
      safe m u T.2.code ∧ R n u T.1 T.2.next (run u T.2.code)) :
    Verifies e Q R := by
  intro s initial before hQ hs
  let T := e ⟨s.next, []⟩
  have E : e s = (T.1, ⟨T.2.next,s.code++T.2.code⟩) := hAppend s
  have hP := h s.next before hQ
  have H := hFresh s
  refine ⟨H.1,hAppend.concat_safe s initial hs hP.1,?_,fun j hj => hFresh.preserves s initial j hj⟩
  change R s.next before (e s).1 (e s).2.next (run initial (e s).2.code)
  rw [E]
  change R s.next before T.1 T.2.next (run initial (s.code++T.2.code))
  rw [run_append]
  exact hP.2


theorem fresh_profile_window {m : ℕ} (sa zero u₂ : ℕ) :
    Fresh (profileWindow (m := m) sa zero u₂) := by
  unfold profileWindow
  repeat first
  | exact fresh_constant _
  | exact fresh_add _ _
  | exact fresh_sub _ _
  | exact fresh_prod _ _
  | exact fresh_div _ _
  | exact fresh_neg _
  | exact fresh_root _ _
  | exact fresh_select _ _ _
  | exact fresh_product _ _ _
  | exact fresh_quotient _ _ _
  | exact fresh_clip _ _ _
  | exact fresh_horner_constants _ _ _
  | exact fresh_horner_wires _ _ _
  | exact fresh_multiplyConst _ _
  | exact Fresh.pure _
  | apply Fresh.bind
  | intro

theorem fresh_profile_low {m : ℕ} (sa zero lam u u₂ : ℕ) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) :
    Fresh (profileLow (m := m) sa zero lam u u₂ C i) := by
  unfold profileLow
  repeat first
  | exact fresh_constant _
  | exact fresh_add _ _
  | exact fresh_sub _ _
  | exact fresh_prod _ _
  | exact fresh_div _ _
  | exact fresh_neg _
  | exact fresh_root _ _
  | exact fresh_select _ _ _
  | exact fresh_product _ _ _
  | exact fresh_quotient _ _ _
  | exact fresh_clip _ _ _
  | exact fresh_horner_constants _ _ _
  | exact fresh_horner_wires _ _ _
  | exact fresh_multiplyConst _ _
  | exact Fresh.pure _
  | apply Fresh.bind
  | intro

theorem fresh_profile_phase {r : ℕ} (hr : 3 ≤ r) (sa two u u₂ lam : ℕ) (C : HermiteIntegerEvaluator.Constants) :
    Fresh (profilePhase hr sa two u u₂ lam C) := by
  unfold profilePhase
  repeat first
  | exact fresh_constant _
  | exact fresh_add _ _
  | exact fresh_sub _ _
  | exact fresh_prod _ _
  | exact fresh_div _ _
  | exact fresh_neg _
  | exact fresh_root _ _
  | exact fresh_select _ _ _
  | exact fresh_product _ _ _
  | exact fresh_quotient _ _ _
  | exact fresh_clip _ _ _
  | exact fresh_horner_constants _ _ _
  | exact fresh_horner_wires _ _ _
  | exact fresh_multiplyConst _ _
  | exact Fresh.pure _
  | apply Fresh.bind
  | intro

theorem fresh_profile_high {r : ℕ} (hr : 3 ≤ r) (sa two four θ d g : ℕ) (C : HermiteIntegerEvaluator.Constants) (i : Inputs) :
    Fresh (profileHigh hr sa two four θ d g C i) := by
  unfold profileHigh
  repeat first
  | exact fresh_constant _
  | exact fresh_add _ _
  | exact fresh_sub _ _
  | exact fresh_prod _ _
  | exact fresh_div _ _
  | exact fresh_neg _
  | exact fresh_root _ _
  | exact fresh_select _ _ _
  | exact fresh_product _ _ _
  | exact fresh_quotient _ _ _
  | exact fresh_clip _ _ _
  | exact fresh_horner_constants _ _ _
  | exact fresh_horner_wires _ _ _
  | exact fresh_multiplyConst _ _
  | exact Fresh.pure _
  | apply Fresh.bind
  | intro

theorem fresh_profile_threshold {m : ℕ} (sa zero two low high window : ℕ) (i : Inputs) :
    Fresh (profileThreshold (m := m) sa zero two low high window i) := by
  unfold profileThreshold
  repeat first
  | exact fresh_constant _
  | exact fresh_add _ _
  | exact fresh_sub _ _
  | exact fresh_prod _ _
  | exact fresh_div _ _
  | exact fresh_neg _
  | exact fresh_root _ _
  | exact fresh_select _ _ _
  | exact fresh_product _ _ _
  | exact fresh_quotient _ _ _
  | exact fresh_clip _ _ _
  | exact fresh_horner_constants _ _ _
  | exact fresh_horner_wires _ _ _
  | exact fresh_multiplyConst _ _
  | exact Fresh.pure _
  | apply Fresh.bind
  | intro

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic

set_option autoImplicit false

namespace HermiteArithmeticTrace

def Executes {m : ℕ} (e : Emitter m ℕ) (Q : ℕ → LiveValues → Prop) (F : LiveValues → ℤ) : Prop :=
  ∀ s initial, let before := run initial s.code
    Q s.next before →
      let T := e s
      let after := run initial T.2.code
      s.next ≤ T.2.next ∧ T.1 < T.2.next ∧ after T.1 = F before ∧
        ∀ j < s.next, after j = before j

theorem Executes.emit {m : ℕ} (op : Operation) :
    Executes (emit (m := m) op) (fun _ _ => True) (fun u => op.eval u) := by
  intro s initial before hp T after
  have H : after = Instruction.step before ⟨op,s.next⟩ := by
    change run initial (s.code ++ [⟨op,s.next⟩]) = _
    rw [run_append]
    rfl
  change s.next ≤ s.next+1 ∧ s.next < s.next+1 ∧ after s.next = _ ∧ _
  rw [H]
  exact ⟨by omega,by omega,Function.update_self ..,fun _ h => Function.update_of_ne (Nat.ne_of_lt h) _ _⟩

theorem Executes.bind {m : ℕ} {a : Emitter m ℕ} {b : ℕ → Emitter m ℕ}
    {P Q : ℕ → LiveValues → Prop} {R : ℕ → ℕ → LiveValues → Prop}
    {F : LiveValues → ℤ} {G : ℕ → LiveValues → ℤ} {H : LiveValues → ℤ}
    (ha : Executes a P F) (hb : ∀ i, Executes (b i) (R i) (G i))
    (hP : ∀ n u, Q n u → P n u)
    (hG : ∀ n u v i n', Q n u → n ≤ n' → i < n' →
      v i = F u → (∀ j < n, v j = u j) → R i n' v ∧ G i v = H u) :
    Executes (a >>= b) Q H := by
  intro s initial before hQ
  let T := a s
  let mid := run initial T.2.code
  let U := b T.1 T.2
  have E := ha s initial (hP s.next before hQ)
  have J := hG s.next before mid T.1 T.2.next hQ E.1 E.2.1 E.2.2.1 E.2.2.2
  have I := hb T.1 T.2 initial J.1
  change s.next ≤ U.2.next ∧ U.1 < U.2.next ∧ _ ∧ _
  exact ⟨E.1.trans I.1,I.2.1,I.2.2.1.trans J.2,
    fun j hj => (I.2.2.2 j (hj.trans_le E.1)).trans (E.2.2.2 j hj)⟩

theorem Executes.product {m : ℕ} (s a b : ℕ) :
    Executes (product (m := m) s a b) (fun n _ => s < n) (fun u => (u a*u b)/u s) := by
  refine Executes.bind (Executes.emit (.mul a b)) (fun i => Executes.emit (.div i s))
    (fun _ _ _ => trivial) ?_
  intro n u v i n' h hn hi hOut hKeep
  change v i = u a*u b at hOut
  change True ∧ v i/v s = _
  rw [hOut,hKeep s h]
  exact ⟨trivial,rfl⟩

theorem Executes.horner {m : ℕ} (p sa t : ℕ) (as : List ℕ) :
    Executes (hornerFromWires (m := m) sa t as)
      (fun n u => sa < n ∧ t < n ∧ (∀ j ∈ as, j < n) ∧ u sa = HermiteIntegerEvaluator.scale p)
      (fun u => HermiteIntegerEvaluator.horner p (u t) (as.map u)) := by
  induction as with
  | nil =>
    intro s u before h
    exact (Executes.emit (.constant 0)) s u trivial
  | cons a as ih =>
    let P (i n : ℕ) (v : LiveValues) :=
      sa < n ∧ a < n
    have H (i : ℕ) :
        Executes (HermiteArithmeticTrace.product (m := m) sa t i >>= add a)
          (P i) (fun u => u a+(u t*u i)/u sa) := by
      refine Executes.bind (Executes.product sa t i) (fun j => Executes.emit (.add a j)) ?_ ?_
      · intro n u h
        exact h.1
      · intro n u v j n' h hn hj hOut keep
        change True ∧ v a+v j = _
        rw [keep a h.2,hOut]
        exact ⟨trivial,rfl⟩
    refine Executes.bind ih H ?_ ?_
    · intro n u h
      exact ⟨h.1,h.2.1,fun j hj => h.2.2.1 _ (List.mem_cons_of_mem _ hj),h.2.2.2⟩
    · intro n u v i n' h hn hi hOut keep
      have ha := h.2.2.1 a (List.mem_cons_self ..)
      have hs := h.1
      have ht := h.2.1
      refine ⟨⟨hs.trans_le hn,ha.trans_le hn⟩,?_⟩
      rw [keep a ha,keep t ht,keep sa hs,h.2.2.2,hOut]
      rfl

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

namespace HermiteArithmeticTrace

def Build.retag {m : ℕ} (s : Build m) (m' : ℕ) : Build m' := ⟨s.next,s.code⟩

def SameEmitter {m m' : ℕ} {α : Type} (a : Emitter m α) (b : Emitter m' α) : Prop :=
  ∀ s, b (s.retag m') = ((a s).1,(a s).2.retag m')

theorem SameEmitter.emit {m m' : ℕ} (i : Operation) :
    SameEmitter (emit (m := m) i) (emit (m := m') i) := fun _ => rfl

theorem SameEmitter.pure {m m' : ℕ} {α : Type} (a : α) :
    SameEmitter (pure a : Emitter m α) (pure a : Emitter m' α) := fun _ => rfl

theorem SameEmitter.bind {m m' : ℕ} {α β : Type}
    {a : Emitter m α} {a' : Emitter m' α} {b : α → Emitter m β} {b' : α → Emitter m' β}
    (ha : SameEmitter a a') (hb : ∀ x, SameEmitter (b x) (b' x)) :
    SameEmitter (a >>= b) (a' >>= b') := by
  intro s
  change b' (a' (s.retag m')).1 (a' (s.retag m')).2 =
    ((b (a s).1 (a s).2).1,(b (a s).1 (a s).2).2.retag m')
  rw [ha s]
  exact hb (a s).1 (a s).2

theorem SameEmitter.mapM {m m' : ℕ} {α β : Type}
    {a : α → Emitter m β} {b : α → Emitter m' β} (h : ∀ x, SameEmitter (a x) (b x))
    (xs : List α) : SameEmitter (xs.mapM a) (xs.mapM b) := by
  induction xs with
  | nil => exact SameEmitter.pure []
  | cons x xs ih =>
    rw [List.mapM_cons,List.mapM_cons]
    exact SameEmitter.bind (h x) (fun y => SameEmitter.bind ih (fun ys => SameEmitter.pure (y::ys)))

theorem same_selectScale {m m' : ℕ} (C : Constants) (q k current : ℕ) (xs : List ℕ) :
    SameEmitter (selectScale (m := m) C q k current xs) (selectScale (m := m') C q k current xs) := by
  induction xs generalizing current with
  | nil => exact SameEmitter.pure current
  | cons w ws ih =>
    simp only [selectScale,sub,neg,add,constant,chooseBySign]
    repeat first | exact SameEmitter.emit _ | apply SameEmitter.bind | intro x | apply ih

theorem same_selectLowCoefficient {m m' : ℕ} (C : Constants) (k j current : ℕ) (xs : List ℕ) :
    SameEmitter (selectLowCoefficient (m := m) C k j current xs)
      (selectLowCoefficient (m := m') C k j current xs) := by
  induction xs generalizing current with
  | nil => exact SameEmitter.pure current
  | cons w ws ih =>
    simp only [selectLowCoefficient,sub,neg,add,constant,chooseBySign]
    repeat first | exact SameEmitter.emit _ | apply SameEmitter.bind | intro x | apply ih

theorem same_compileTag {m m' : ℕ} (K q k j odd negative : ℕ) (C : Constants) :
    SameEmitter (compileTag (m := m) K q k j odd negative C)
      (compileTag (m := m') K q k j odd negative C) := by
  simp only [compileTag,sub,neg,add,constant,multiplyConst,prod]
  repeat first
  | exact SameEmitter.emit _
  | exact same_selectScale _ _ _ _ _
  | exact SameEmitter.mapM (fun j => same_selectLowCoefficient C k j _ _) _
  | exact SameEmitter.pure _
  | apply SameEmitter.bind
  | intro x

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic

set_option autoImplicit false
set_option linter.all false

namespace HermiteArithmeticTrace

def ExactFragment {m : ℕ} {α : Type} (e : Emitter m α)
    (Q : ℕ → LiveValues → Prop)
    (R : ℕ → LiveValues → α → ℕ → LiveValues → Prop) : Prop :=
  ∀ s initial, let before := run initial s.code
    Q s.next before →
      let T := e s
      let after := run initial T.2.code
      s.next ≤ T.2.next ∧ R s.next before T.1 T.2.next after ∧
        ∀ j < s.next, after j = before j

theorem ExactFragment.of_executes {m : ℕ} {e : Emitter m ℕ}
    {Q : ℕ → LiveValues → Prop} {F : LiveValues → ℤ} (h : Executes e Q F) :
    ExactFragment e Q (fun _ u a n v => a < n ∧ v a = F u) := by
  intro s u before hQ
  obtain ⟨hn,ha,hOut,hKeeps⟩ := h s u hQ
  exact ⟨hn,⟨ha,hOut⟩,hKeeps⟩

theorem ExactFragment.fragment {m : ℕ} {α : Type} {e : Emitter m α}
    {Q : ℕ → LiveValues → Prop} {R : ℕ → LiveValues → α → ℕ → LiveValues → Prop}
    (hAppend : Appends e) (hFresh : Fresh e)
    (hLocal : ∀ start u, Q start u → let T := e ⟨start,[]⟩
      R start u T.1 T.2.next (run u T.2.code)) : ExactFragment e Q R := by
  intro s initial before hQ
  refine ⟨(hFresh s).1,?_,hFresh.preserves s initial⟩
  let T := e ⟨s.next, []⟩
  have E : e s = (T.1, ⟨T.2.next, s.code ++ T.2.code⟩) := hAppend s
  rw [E]
  change R s.next before T.1 T.2.next (run initial (s.code ++ T.2.code))
  rw [run_append]
  exact hLocal s.next before hQ

theorem ExactFragment.pure {m : ℕ} {α : Type} (a : α) (Q : ℕ → LiveValues → Prop) :
    ExactFragment (pure a : Emitter m α) Q (fun _ _ x _ _ => x = a) :=
  fun _ _ _ => ⟨le_rfl,rfl,fun _ _ => rfl⟩

theorem ExactFragment.weaken {m : ℕ} {α : Type} {e : Emitter m α}
    {P Q : ℕ → LiveValues → Prop} {R : ℕ → LiveValues → α → ℕ → LiveValues → Prop}
    (h : ExactFragment e P R) (hP : ∀ n u, Q n u → P n u) :
    ExactFragment e Q R := fun s u hQ => h s u (hP _ _ hQ)

theorem ExactFragment.bind {m : ℕ} {α β : Type} {a : Emitter m α} {b : α → Emitter m β}
    {Qa Q : ℕ → LiveValues → Prop} {Qb : α → ℕ → LiveValues → Prop}
    {Ra : ℕ → LiveValues → α → ℕ → LiveValues → Prop}
    {Rb : α → ℕ → LiveValues → β → ℕ → LiveValues → Prop}
    {R : ℕ → LiveValues → β → ℕ → LiveValues → Prop}
    (ha : ExactFragment a Qa Ra) (hb : ∀ x, ExactFragment (b x) (Qb x) (Rb x))
    (hQ : ∀ n u, Q n u → Qa n u)
    (hMid : ∀ n u x n' v, Q n u → n ≤ n' → Ra n u x n' v →
      (∀ j < n, v j = u j) → Qb x n' v)
    (hOut : ∀ n u x n' v y n'' w, Q n u → n ≤ n' → n' ≤ n'' →
      Ra n u x n' v → Rb x n' v y n'' w →
      (∀ j < n, v j = u j) → (∀ j < n', w j = v j) → R n u y n'' w) :
    ExactFragment (a >>= b) Q R := by
  intro s initial before hs
  let Ta := a s
  let mid := run initial Ta.2.code
  let Tb := b Ta.1 Ta.2
  let after := run initial Tb.2.code
  have H := ha s initial (hQ _ _ hs)
  have J := hb Ta.1 Ta.2 initial (hMid s.next before Ta.1 Ta.2.next mid hs H.1 H.2.1 H.2.2)
  change s.next ≤ Tb.2.next ∧ R s.next before Tb.1 Tb.2.next after ∧ _
  refine ⟨H.1.trans J.1,?_,?_⟩
  · exact hOut s.next before Ta.1 Ta.2.next mid Tb.1 Tb.2.next after hs
      H.1 J.1 H.2.1 J.2.1 H.2.2 J.2.2
  · intro j hj
    exact (J.2.2 j (hj.trans_le H.1)).trans (H.2.2 j hj)

theorem ExactFragment.retag_of_verifies {m w : ℕ} {α : Type}
    {a : Emitter w α} {e : Emitter m α} {Q : ℕ → LiveValues → Prop}
    {R : ℕ → LiveValues → α → ℕ → LiveValues → Prop}
    (ha : Appends e) (hf : Fresh e) (hSame : SameEmitter a e) (h : Verifies a Q R) :
    ExactFragment e Q R := by
  apply ExactFragment.fragment ha hf
  intro start u hQ
  let s : Build w := ⟨start,[]⟩
  have S := h s u hQ trivial
  have E := hSame s
  change e ⟨start,[]⟩ = ((a s).1,(a s).2.retag m) at E
  rw [E]
  exact S.2.2.1

end HermiteArithmeticTrace


open HermiteIntegerEvaluator Section5Verified.HermiteArithmetic

set_option autoImplicit false

namespace HermiteArithmeticTrace

theorem satisfies_sub {m : ℕ} (a b : ℕ) :
    Satisfies (sub (m := m) a b)
      (fun n u => a < n ∧ (u a).natAbs+(u b).natAbs < 2^m) (fun u => u a-u b) := by
  refine Satisfies.bind (Satisfies.emit (.neg b)) (fun i => Satisfies.emit (.add a i)) ?_ ?_
  · intro n u h; trivial
  · intro n u v i n' h hn hi hOut hKeep
    change v i = -u b at hOut
    change ((v a).natAbs+(v i).natAbs < 2^m) ∧ v a+v i = _
    rw [hOut,hKeep a h.1,Int.natAbs_neg,← sub_eq_add_neg]
    exact ⟨h.2,rfl⟩

private def selectThreshold {m : ℕ} (tag current : ℕ) (limit value : ℤ) : Emitter m ℕ :=
  (constant limit >>= sub tag) >>= fun pred => constant value >>= chooseBySign pred current

private theorem satisfies_choose_const {m : ℕ} (pred current : ℕ) (value : ℤ) :
    Satisfies (do chooseBySign (m := m) pred current (← constant value))
      (fun n u => pred < n ∧ current < n ∧ value.natAbs < 2^m)
      (fun u => if u pred < 0 then u current else value) := by
  refine Satisfies.bind (Satisfies.emit (.constant value))
    (fun c => Satisfies.emit (.select pred current c)) ?_ ?_
  · intro n u h
    exact h.2.2
  · intro n u v i n' h hn hi hOut hKeep
    change v i = value at hOut
    change True ∧ (if v pred < 0 then v current else v i) = _
    rw [hOut,hKeep pred h.1,hKeep current h.2.1]
    exact ⟨trivial,rfl⟩

theorem satisfies_sub_const {m : ℕ} (tag : ℕ) (limit : ℤ) :
    Satisfies (do sub (m := m) tag (← constant limit))
      (fun n u => tag < n ∧ (u tag).natAbs+limit.natAbs < 2^m)
      (fun u => u tag-limit) := by
  refine Satisfies.bind (Satisfies.emit (.constant limit)) (satisfies_sub tag) ?_ ?_
  · intro n u h
    change limit.natAbs < 2^m
    omega
  · intro n u v i n' h hn hi hOut hKeep
    change v i = limit at hOut
    rw [hOut,hKeep tag h.1]
    exact ⟨⟨h.1.trans_le hn,h.2⟩,rfl⟩

theorem satisfies_selectThreshold {m : ℕ} (tag current : ℕ) (limit value : ℤ) :
    Satisfies (selectThreshold (m := m) tag current limit value)
      (fun n u => tag < n ∧ current < n ∧
        (u tag).natAbs + limit.natAbs < 2^m ∧ value.natAbs < 2^m)
      (fun u => if u tag < limit then u current else value) := by
  unfold selectThreshold
  refine Satisfies.bind (satisfies_sub_const tag limit)
    (fun j => satisfies_choose_const j current value) ?_ ?_
  · intro n u h
    exact ⟨h.1,h.2.2.1⟩
  · intro n u v j n' h hn hj hOut hKeep
    change (j < n' ∧ current < n' ∧ value.natAbs < 2^m) ∧
      (if v j < 0 then v current else value) = _
    refine ⟨⟨hj,h.2.1.trans_le hn,h.2.2.2⟩,?_⟩
    simp only [hOut,hKeep current h.2.1,sub_neg]

def pick (inputs : List (ℤ × ℤ)) (tag current : ℤ) : ℤ :=
  inputs.foldl (fun c kv => if tag < kv.1 then c else kv.2) current

def emitLookup {m : ℕ} (tag current : ℕ) : List (ℤ × ℤ) → Emitter m ℕ
  | [] => pure current
  | (limit,value)::rest => do
    let j ← selectThreshold tag current limit value
    emitLookup tag j rest

theorem satisfies_lookup {m : ℕ} (tag current : ℕ) (xs : List (ℤ × ℤ)) :
    Satisfies (emitLookup (m := m) tag current xs)
      (fun n u => tag < n ∧ current < n ∧
        ∀ kv ∈ xs, (u tag).natAbs+kv.1.natAbs < 2^m ∧ kv.2.natAbs < 2^m)
      (fun u => pick xs (u tag) (u current)) := by
  induction xs generalizing current with
  | nil =>
    intro s u before h hs
    exact ⟨le_rfl,h.2.1,hs,rfl,fun _ _ => rfl⟩
  | cons kv tail ih =>
    obtain ⟨limit,value⟩ := kv
    change Satisfies (selectThreshold tag current limit value >>= fun j => emitLookup tag j tail) _ _
    refine Satisfies.bind (satisfies_selectThreshold tag current limit value) ih ?_ ?_
    · intro n u h
      exact ⟨h.1,h.2.1,(h.2.2 (limit,value) (by simp)).1,(h.2.2 (limit,value) (by simp)).2⟩
    · intro n u v j n' h hn hj hOut hKeep
      have E := hKeep tag h.1
      refine ⟨⟨h.1.trans_le hn,hj,?_⟩,?_⟩
      · intro kv hk
        rw [E]
        exact h.2.2 kv (List.mem_cons_of_mem _ hk)
      · rw [E,hOut]
        rfl

theorem pick_append (xs ys : List (ℤ × ℤ)) (tag current : ℤ) :
    pick (xs++ys) tag current = pick ys tag (pick xs tag current) := List.foldl_append

theorem pick_below (xs : List (ℤ × ℤ)) (tag current : ℤ)
    (h : ∀ kv ∈ xs, tag < kv.1) : pick xs tag current = current := by
  induction xs generalizing current with
  | nil => rfl
  | cons i is ih =>
    change pick is tag (if tag < i.1 then current else i.2) = current
    rw [if_pos (h i (by simp))]
    exact ih current (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem pick_at_boundary (xs ys : List (ℤ × ℤ)) (tag current limit value : ℤ)
    (h : limit ≤ tag) (H : ∀ kv ∈ ys, tag < kv.1) :
    pick (xs ++ (limit,value)::ys) tag current = value := by
  rw [pick_append]
  change pick ys tag (if tag < limit then pick xs tag current else value) = value
  rw [if_neg (not_lt.mpr h)]
  exact pick_below ys tag value H

theorem pick_range_last (n j : ℕ) (tag base : ℤ)
    (limit value : ℕ → ℤ) (hj : j < n) (h : limit j ≤ tag)
    (hi : ∀ i, j < i → i < n → tag < limit i) :
    pick ((List.range n).map fun i => (limit i,value i)) tag base = value j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.map_append,pick_append]
    change (if tag < limit n then pick ((List.range n).map fun i => (limit i,value i)) tag base
      else value n) = value j
    by_cases E : n = j
    · subst n
      simp only [if_neg (not_lt.mpr h)]
    · have hJ : j < n := by omega
      rw [if_pos (hi n hJ (by omega))]
      exact ih hJ (fun i hI hi' => hi i hI (by omega))

theorem selectScale_eq_lookup {m : ℕ} (C : Constants) (q k current : ℕ) (xs : List ℕ) :
    selectScale (m := m) C q k current xs =
      emitLookup k current (xs.map fun w => (widthThreshold q w,C.packetScale w)) := by
  induction xs generalizing current with
  | nil => rfl
  | cons w ws ih =>
    simp only [selectScale,List.map_cons,emitLookup,selectThreshold,bind_assoc]
    simp only [ih]

theorem selectLowCoefficient_eq_lookup {m : ℕ} (C : Constants) (k i current : ℕ) (xs : List ℕ) :
    selectLowCoefficient (m := m) C k i current xs =
      emitLookup k current (xs.map fun j : ℕ => ((j:ℤ),(C.lowCoefficients j).getD i 0)) := by
  induction xs generalizing current with
  | nil => rfl
  | cons w ws ih =>
    simp only [selectLowCoefficient,List.map_cons,emitLookup,selectThreshold,bind_assoc]
    simp only [ih]

theorem pickScale_eq (C : Constants) (q k : ℕ) (base : ℤ)
    (hw : (q+(k+1).log2)/2+2 ≤ q) :
    pick ((List.range (q+1)).map fun w => (widthThreshold q w,C.packetScale w)) k base =
      C.packetScale ((q+(k+1).log2)/2+2) := by
  have H := widthThreshold_correct q ((q+(k+1).log2)/2+2) k
  apply pick_range_last _ _ _ _ _ _ (by omega) (H.mpr le_rfl)
  intro i hi _
  exact lt_of_not_ge (fun h => (not_lt.mpr ((widthThreshold_correct q i k).mp h)) hi)

theorem pickLowCoefficient_eq (C : Constants) (K k i : ℕ) (base : ℤ) (h : k < K) :
    pick ((List.range K).map fun j : ℕ => ((j:ℤ),(C.lowCoefficients j).getD i 0)) k base =
      (C.lowCoefficients k).getD i 0 := by
  apply pick_range_last _ k _ _ _ _ h (by exact_mod_cast le_rfl (a := k))
  intro j hj _
  exact_mod_cast hj

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic

set_option autoImplicit false

namespace HermiteArithmeticTrace

theorem satisfies_min {m : ℕ} (a b : ℕ) :
    Satisfies (min (m := m) a b)
      (fun n u => a < n ∧ b < n ∧ (u a).natAbs+(u b).natAbs < 2^m)
      (fun u => Min.min (u a) (u b)) := by
  refine Satisfies.bind (satisfies_sub a b) (fun d => Satisfies.emit (.select d a b)) ?_ ?_
  · intro n u h
    exact ⟨h.1,h.2.2⟩
  · intro n u v d n' h hn hd hOut hKeep
    change True ∧ (if v d < 0 then v a else v b) = _
    rw [hOut,hKeep a h.1,hKeep b h.2.1]
    constructor
    · trivial
    · by_cases H : u a < u b
      · simp only [sub_neg.mpr H,if_true,min_eq_left H.le]
      · simp only [show ¬u a-u b<0 from fun q => H (sub_neg.mp q),if_false,min_eq_right (not_lt.mp H)]

theorem satisfies_max {m : ℕ} (a b : ℕ) :
    Satisfies (max (m := m) a b)
      (fun n u => a < n ∧ b < n ∧ (u a).natAbs+(u b).natAbs < 2^m)
      (fun u => Max.max (u a) (u b)) := by
  refine Satisfies.bind (satisfies_sub a b) (fun d => Satisfies.emit (.select d b a)) ?_ ?_
  · intro n u h
    exact ⟨h.1,h.2.2⟩
  · intro n u v d n' h hn hd hOut hKeep
    change True ∧ (if v d < 0 then v b else v a) = _
    rw [hOut,hKeep a h.1,hKeep b h.2.1]
    constructor
    · trivial
    · by_cases H : u a < u b
      · simp only [sub_neg.mpr H,if_true,max_eq_right H.le]
      · simp only [show ¬u a-u b<0 from fun q => H (sub_neg.mp q),if_false,max_eq_left (not_lt.mp H)]

theorem satisfies_clip {m : ℕ} (a b x H : ℕ) (hH : H+H < 2^m) :
    Satisfies (clip (m := m) a b x)
      (fun n u => a < n ∧ b < n ∧ x < n ∧ (u a).natAbs ≤ H ∧ (u b).natAbs ≤ H ∧ (u x).natAbs ≤ H)
      (fun u => Max.max (u a) (Min.min (u b) (u x))) := by
  refine Satisfies.bind (satisfies_min b x) (satisfies_max a) ?_ ?_
  · intro n u h
    exact ⟨h.2.1,h.2.2.1,(Nat.add_le_add h.2.2.2.2.1 h.2.2.2.2.2).trans_lt hH⟩
  · intro n u v d n' h hn hd hOut hKeep
    rw [hOut,hKeep a h.1]
    refine ⟨⟨h.1.trans_le hn,hd,?_⟩,rfl⟩
    refine (Nat.add_le_add h.2.2.2.1 ?_).trans_lt hH
    rcases min_choice (u b) (u x) with E|E
    · rw [E]
      exact h.2.2.2.2.1
    · rw [E]
      exact h.2.2.2.2.2

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace HermiteArithmeticTrace

theorem min_by_difference (x y : ℤ) :
    (if x + -y < 0 then x else y) = Min.min x y := by
  rw [← sub_eq_add_neg]
  by_cases h : x < y
  · simp only [sub_neg.mpr h,if_true,min_eq_left h.le]
  · simp only [show ¬x-y<0 from fun H => h (sub_neg.mp H),if_false,min_eq_right (not_lt.mp h)]

theorem max_by_difference (x y : ℤ) :
    (if x + -y < 0 then y else x) = Max.max x y := by
  rw [← sub_eq_add_neg]
  by_cases h : x < y
  · simp only [sub_neg.mpr h,if_true,max_eq_right h.le]
  · simp only [show ¬x-y<0 from fun H => h (sub_neg.mp H),if_false,max_eq_left (not_lt.mp h)]

theorem portable_sqrt_matches (p : ℕ) (l : ℤ) (hl : 0 ≤ l) :
    (Nat.sqrt (l*scale p).natAbs:ℤ) = squareRoot p l := by
  have E (w : ℤ) (hw : 0 ≤ w) : w.toNat = w.natAbs := by
    have H := Int.toNat_add_toNat_neg_eq_natAbs w
    rw [Int.toNat_of_nonpos (neg_nonpos.mpr hw), Nat.add_zero] at H
    exact H
  rw [squareRoot,Int.natAbs_mul,E l hl,E (scale p) (scale_pos p).le]

theorem coordinates_raw_run (r p start : ℕ) (hr : 3 ≤ r) (C : Constants) (i : Inputs) (u : LiveValues)
    (hOffset : i.offset < start) (hDegree : i.twiceLambda < start)
    (hDegree₀ : 0 ≤ u i.twiceLambda) (hGrid : 0 ≤ C.boundU)
    (hp : 1 ≤ p) :
    let T := profileCoordinates hr p C i ⟨start,[]⟩
    let v := run u T.2.code
    let (Q, z, two, four, l, d, x, x₂) := T.1
    let lam := u i.twiceLambda * (scale p/2)
    let coord := HermiteIntegerEvaluator.clip (-C.boundU) C.boundU
      (ratio p (u i.offset*C.gridStep) (2*squareRoot p lam))
    v Q = scale p ∧ v z = 0 ∧ v two = 2 ∧ v four = 4 ∧ v l = lam ∧
      v d = squareRoot p lam ∧ v x = coord ∧ v x₂ = square p coord := by
  intro T v
  dsimp only [T,v,profileCoordinates,constant,add,div,prod,root,neg,quotient,product,sub,clip,min,max,chooseBySign,emit,
    Bind.bind,Pure.pure,StateT.bind,StateT.pure,run,Instruction.step,Operation.eval]
  simp (config := {maxSteps := 1000000}) (disch := omega) only [List.nil_append,List.append_assoc,List.cons_append,List.foldl_cons,List.foldl_nil,
    Instruction.step,Operation.eval,Function.update_self,Function.update_of_ne,Int.reduceNeg,Int.neg_neg,sub_eq_add_neg,sub_neg]
  have hl : 0 ≤ u i.twiceLambda*(scale p/2) :=
    mul_nonneg hDegree₀ (Int.ediv_nonneg (scale_pos p).le (by norm_num))
  simp only [portable_sqrt_matches p _ hl,min_by_difference,max_by_difference, HermiteIntegerEvaluator.clip,
    ratio,square,multiply,and_self]

end HermiteArithmeticTrace


set_option autoImplicit false

namespace Section5Verified.HermiteArithmetic

def Operation.literalFits (H : ℕ) : Operation → Prop
  | .constant a => a.natAbs ≤ H
  | _ => True

theorem Operation.inputs_fit {H : ℕ} {u : ℕ → ℤ} (op : Operation)
    (h : ∀ i, (u i).natAbs ≤ H) (hConst : op.literalFits H) :
    ∀ a ∈ op.inputs u, a.natAbs ≤ H := by
  cases op <;> simp only [Operation.inputs,List.mem_cons,List.mem_nil_iff,or_false] <;> aesop

theorem Operation.literal_fits_mono (op : Operation) {a b : ℕ} (h : a ≤ b)
    (H : op.literalFits a) : op.literalFits b := by
  cases op <;> simp only [Operation.literalFits] at * <;> first | trivial | exact H.trans h

theorem Operation.result_bound {H : ℕ} {u : ℕ → ℤ} (op : Operation)
    (hH : 2 ≤ H) (h : ∀ i, (u i).natAbs ≤ H) (hConst : op.literalFits H) :
    (op.eval u).natAbs ≤ H^2 := by
  have H₂ : H ≤ H^2 := by
    rw [pow_two]
    have J := Nat.mul_le_mul_right H (show 1 ≤ H by omega)
    simpa only [one_mul] using J
  cases op with
  | constant a => exact hConst.trans H₂
  | neg a =>
    change (-u a).natAbs ≤ H^2
    rw [Int.natAbs_neg]
    exact (h a).trans H₂
  | add a b =>
    change (u a+u b).natAbs ≤ H^2
    refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (h a) (h b)).trans ?_)
    rw [pow_two]
    have J := Nat.mul_le_mul_right H hH
    omega
  | mul a b =>
    change (u a*u b).natAbs ≤ H^2
    rw [Int.natAbs_mul,pow_two]
    exact Nat.mul_le_mul (h _) (h _)
  | div a b => exact (Int.natAbs_ediv_le_natAbs _ _).trans ((h a).trans H₂)
  | sqrt a =>
    change (Nat.sqrt (u a).natAbs:ℤ).natAbs ≤ H^2
    rw [Int.natAbs_natCast]
    exact (Nat.sqrt_le_self _).trans ((h a).trans H₂)
  | select a b c =>
    change (if u a < 0 then u b else u c).natAbs ≤ H^2
    split_ifs
    · exact (h b).trans H₂
    · exact (h c).trans H₂

theorem run_fixed_block_bound (H : ℕ) (u : ℕ → ℤ) (code : List Instruction)
    (hH : 2 ≤ H) (hu : ∀ j, (u j).natAbs ≤ H) (hc : ∀ i ∈ code, i.op.literalFits H) :
    ∀ j, (run u code j).natAbs ≤ H^(2^code.length) := by
  induction code generalizing H u with
  | nil => simpa [run] using hu
  | cons i is ih =>
    have HH : H ≤ H^2 := by
      rw [pow_two]
      simpa only [one_mul] using Nat.mul_le_mul_right H (show 1 ≤ H by omega)
    have hS (j : ℕ) : ((i.step u) j).natAbs ≤ H^2 := by
      unfold Instruction.step
      by_cases hj : j = i.dst
      · rw [hj,Function.update_self]
        exact i.op.result_bound hH hu (hc i (by simp))
      · rw [Function.update_of_ne hj]
        exact (hu j).trans HH
    have H' (j : Instruction) (hj : j ∈ is) : j.op.literalFits (H^2) := by
      exact j.op.literal_fits_mono HH (hc j (List.mem_cons_of_mem _ hj))
    intro j
    have J := ih _ _ (hH.trans HH) hS H' j
    rw [← pow_mul] at J
    change (run (i.step u) is j).natAbs ≤ H^2^(is.length+1)
    rw [pow_succ,mul_comm (2^is.length)]
    exact J

theorem safe_fixed_block (m H : ℕ) (u : ℕ → ℤ) (code : List Instruction)
    (hH : 2 ≤ H) (hu : ∀ j, (u j).natAbs ≤ H) (hc : ∀ i ∈ code, i.op.literalFits H)
    (hd : ∀ i : Fin code.length, (code.get i).op.domain (run u (code.take i.val)))
    (hWidth : let B := H^(2^code.length); B*B+2*B+1 < 2^m) :
    safe m u code := by
  let B := H^(2^code.length)
  apply safe_of_prefix_inputs m B u code hWidth
  intro i
  refine ⟨hd i,?_⟩
  apply Operation.inputs_fit
  · intro j
    have H := run_fixed_block_bound H u (code.take i.val) hH hu
      (fun a ha => hc a (List.mem_of_mem_take ha)) j
    refine H.trans ?_
    apply Nat.pow_le_pow_right (by omega)
    apply Nat.pow_le_pow_right (by decide)
    simp only [List.length_take]; exact min_le_right _ _
  · have Hin := hc (code.get i) (List.get_mem _ _)
    have HB : H ≤ B := by
      unfold B
      have HC : H^1 ≤ H^(2^code.length) :=
        Nat.pow_le_pow_right (by omega) (one_le_pow₀ (by decide))
      simpa only [pow_one] using HC
    exact (code.get i).op.literal_fits_mono HB Hin

end Section5Verified.HermiteArithmetic


set_option autoImplicit false

namespace Section5Verified.HermiteArithmetic

def domainSafe (u : ℕ → ℤ) : List Instruction → Prop
  | [] => True
  | i::is => i.op.domain u ∧ domainSafe (i.step u) is

theorem domainSafe_append (u : ℕ → ℤ) (xs ys : List Instruction) :
    domainSafe u (xs++ys) ↔ domainSafe u xs ∧ domainSafe (run u xs) ys := by
  induction xs generalizing u with
  | nil => simp [domainSafe,run]
  | cons i is ih =>
    change (i.op.domain u ∧ domainSafe (i.step u) (is++ys)) ↔
       ((i.op.domain u ∧ domainSafe (i.step u) is) ∧ domainSafe (run (i.step u) is) ys)
    rw [ih,and_assoc]

theorem domainSafe_prefix (u : ℕ → ℤ) (code : List Instruction) (h : domainSafe u code) :
    ∀ i : Fin code.length, (code.get i).op.domain (run u (code.take i.val)) := by
  induction code generalizing u with
  | nil => exact fun i => Fin.elim0 i
  | cons j js ih =>
    intro i
    refine Fin.cases h.1 (fun ii => ?_) i
    exact ih (j.step u) h.2 ii

theorem safe_fixed_block_of_domain (m H : ℕ) (u : ℕ → ℤ) (code : List Instruction)
    (hH : 2 ≤ H) (hu : ∀ j, (u j).natAbs ≤ H) (hc : ∀ i ∈ code, i.op.literalFits H)
    (hd : domainSafe u code)
    (hWidth : let B := H^(2^code.length); B*B+2*B+1 < 2^m) :
    safe m u code :=
  safe_fixed_block m H u code hH hu hc (domainSafe_prefix u code hd) hWidth

end Section5Verified.HermiteArithmetic


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace HermiteArithmeticTrace

private theorem step_at_Local_HermiteOscillatorPreludeRun (u : LiveValues) (op : Operation) (reg : ℕ) :
    (Instruction.mk op reg).step u reg = op.eval u := Function.update_self ..

private theorem step_other_Local_HermiteOscillatorPreludeRun (u : LiveValues) (op : Operation) (dst reg : ℕ) (h : reg ≠ dst) :
    (Instruction.mk op dst).step u reg = u reg := Function.update_of_ne h _ _


def phasePrelude {r : ℕ} (hr : 3 ≤ r) (sa u u₂ : ℕ) : Emitter (r*2) (ℕ × ℕ × ℕ) := do
  let a ← sub sa u₂
  let b ← prod a sa
  let g ← root hr b
  let c ← add sa g
  let t ← quotient sa u c
  let t₂ ← product sa t t
  pure (g,t,t₂)

def trigPrelude {m : ℕ} (sa two four θ : ℕ) (C : Constants) : Emitter m (ℕ × ℕ) := do
  let period ← constant C.period
  let twiceTheta ← prod two θ
  let numerator ← add twiceTheta period
  let denominator ← prod two period
  let periods ← div numerator denominator
  let displacement ← prod period periods
  let reduced ← sub θ displacement
  let v ← div reduced four
  let v₂ ← product sa v v
  pure (v,v₂)

theorem phase_prelude_run (r p start sa x x₂ : ℕ) (hr : 3 ≤ r) (u : LiveValues)
    (hs : sa < start) (hx : x < start) (hx₂ : x₂ < start)
    (hScale : u sa = scale p) (hSquare : u x₂ = square p (u x))
    (hRad : 0 ≤ scale p-square p (u x)) :
    let T := phasePrelude hr sa x x₂ ⟨start,[]⟩
    let v := run u T.2.code
    let (a,b,c) := T.1
    let g := squareRoot p (scale p-square p (u x))
    let t := ratio p (u x) (scale p+g)
    v a = g ∧ v b = t ∧ v c = square p t ∧ domainSafe u T.2.code := by
  intro T v
  dsimp only [T,v,phasePrelude,constant,add,div,prod,root,neg,quotient,product,sub,emit,
    Bind.bind,Pure.pure,StateT.bind,StateT.pure,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil,domainSafe,
    Operation.domain,true_and,and_true]
  have squareWord (z : ℤ) : z*z/scale p = square p z := rfl
  simp (config := {maxSteps := 1000000}) (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,
    step_at_Local_HermiteOscillatorPreludeRun,step_other_Local_HermiteOscillatorPreludeRun,Operation.eval,hScale,hSquare, ← sub_eq_add_neg,ratio,
    squareWord,portable_sqrt_matches p _ hRad]
  have hs₀ := scale_pos p
  have H := mul_nonneg hRad hs₀.le
  norm_num [H,hs₀,show 0 < scale p+squareRoot p (scale p-square p (u x)) by
    unfold squareRoot
    positivity]

theorem trig_prelude_run (m p start sa two four θ : ℕ) (u : LiveValues) (C : Constants)
    (hs : sa < start) (ht : two < start) (hf : four < start) (hθ : θ < start)
    (hScale : u sa = scale p) (hTwo : u two = 2) (hFour : u four = 4) (hP : 0 < C.period) :
    let T := trigPrelude (m := m) sa two four θ C ⟨start,[]⟩
    let a := phaseReduce (u θ) C.period/4
    run u T.2.code T.1.1 = a ∧ run u T.2.code T.1.2 = square p a ∧ domainSafe u T.2.code := by
  intro T a
  dsimp only [T,a,trigPrelude,constant,add,div,prod,neg,product,sub,emit,
    Bind.bind,Pure.pure,StateT.bind,StateT.pure,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil,domainSafe,
    Operation.domain,true_and,and_true]
  simp (config := {maxSteps := 1000000}) (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,
    step_at_Local_HermiteOscillatorPreludeRun,step_other_Local_HermiteOscillatorPreludeRun,Operation.eval,hScale,hTwo,hFour,
    phaseReduce,multiply,square]
  norm_num [hP,scale_pos p,show 0 < 2*C.period by positivity,sub_eq_add_neg]

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

namespace HermiteArithmeticTrace

private theorem step_at_Local_HermiteOscillatorPostludeRun (u : LiveValues) (op : Operation) (reg : ℕ) :
    (Instruction.mk op reg).step u reg = op.eval u := Function.update_self ..

private theorem step_other_Local_HermiteOscillatorPostludeRun (u : LiveValues) (op : Operation) (dst reg : ℕ) (h : reg ≠ dst) :
    (Instruction.mk op dst).step u reg = u reg := Function.update_of_ne h _ _

def phasePostlude {m : ℕ} (sa two u g lam t polynomial : ℕ) : Emitter m ℕ := do
  let arctan ← product sa t polynomial
  let ug ← product sa u g
  let twiceAtan ← prod two arctan
  let phase ← add ug twiceAtan
  product sa lam phase

def lowPrelude {m : ℕ} (sa zero lam u₂ flag : ℕ) (C : Constants) : Emitter m ℕ := do
  let lowLam ← chooseBySign flag lam zero
  let exponent ← product sa lowLam u₂
  let negExponent ← neg exponent
  let divisor ← constant C.lowExpScale
  div negExponent divisor

def highPostlude {r : ℕ} (hr : 3 ≤ r) (sa v cos sinePolynomial d g odd polarity : ℕ) :
    Emitter (r*2) ℕ := do
  let sin ← product sa v sinePolynomial
  let trig ← chooseBySign odd sin cos
  let negTrig ← neg trig
  let signed ← chooseBySign polarity negTrig trig
  let dg ← product sa d g
  let radicand ← prod dg sa
  let denom ← root hr radicand
  quotient sa signed denom

theorem phase_postlude_run {m p start sa two x g lam t polynomial : ℕ} (u : LiveValues)
    (hs : sa < start) (htwo : two < start) (hx : x < start) (hg : g < start)
    (hl : lam < start) (ht : t < start) (hpoly : polynomial < start)
    (hScale : u sa = scale p) (hTwo : u two = 2) :
    let T := phasePostlude (m := m) sa two x g lam t polynomial ⟨start,[]⟩
    run u T.2.code T.1 = multiply p (u lam)
      (multiply p (u x) (u g) + 2*multiply p (u t) (u polynomial)) ∧
        domainSafe u T.2.code := by
  intro T
  dsimp only [T,phasePostlude,add,div,prod,product,emit,Bind.bind,StateT.bind,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil,domainSafe,
    Operation.domain,true_and,and_true]
  simp (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,step_at_Local_HermiteOscillatorPostludeRun,step_other_Local_HermiteOscillatorPostludeRun,
    Operation.eval,hScale,hTwo,multiply,scale_pos,and_self]

theorem low_prelude_run {m p start sa zero lam x₂ flag : ℕ} (u : LiveValues) (C : Constants)
    (hs : sa < start) (hz : zero < start) (hl : lam < start) (hx : x₂ < start) (hf : flag < start)
    (hScale : u sa = scale p) (hZero : u zero = 0) (hDiv : 0 < C.lowExpScale) :
    let T := lowPrelude (m := m) sa zero lam x₂ flag C ⟨start,[]⟩
    run u T.2.code T.1 = -multiply p (if u flag < 0 then u lam else 0) (u x₂)/C.lowExpScale ∧
      domainSafe u T.2.code := by
  intro T
  have H : (0:ℤ) < C.lowExpScale := by exact_mod_cast hDiv
  dsimp only [T,lowPrelude,chooseBySign,constant,div,prod,neg,product,emit,
    Bind.bind,StateT.bind,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil,domainSafe,
    Operation.domain,true_and,and_true]
  simp (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,step_at_Local_HermiteOscillatorPostludeRun,step_other_Local_HermiteOscillatorPostludeRun,
    Operation.eval,hScale,hZero,multiply,scale_pos,and_self,H]

theorem high_postlude_run {r p start sa v cos sin d g odd polarity : ℕ} (hr : 3 ≤ r)
    (u : LiveValues)
    (hs : sa < start) (hv : v < start) (hc : cos < start) (hsi : sin < start)
    (hd : d < start) (hg : g < start) (ho : odd < start) (hp : polarity < start)
    (hScale : u sa = scale p)
    (hRad : 0 ≤ multiply p (u d) (u g))
    (hDen : 0 < squareRoot p (multiply p (u d) (u g))) :
    let T := highPostlude hr sa v cos sin d g odd polarity ⟨start,[]⟩
    let trig := if u odd < 0 then multiply p (u v) (u sin) else u cos
    let signed := if u polarity < 0 then -trig else trig
    run u T.2.code T.1 = ratio p signed (squareRoot p (multiply p (u d) (u g))) ∧
      domainSafe u T.2.code := by
  intro T trig signed
  have H : 0 ≤ multiply p (u d) (u g) * scale p := mul_nonneg hRad (scale_pos p).le
  have mulWord (a b : ℤ) : a*b/scale p = multiply p a b := rfl
  dsimp only [T,trig,signed,highPostlude,chooseBySign,add,div,prod,neg,product,quotient,root,emit,
    Bind.bind,StateT.bind,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil,domainSafe,
    Operation.domain,true_and,and_true]
  simp (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,step_at_Local_HermiteOscillatorPostludeRun,step_other_Local_HermiteOscillatorPostludeRun,
    Operation.eval,hScale,mulWord,portable_sqrt_matches p _ hRad,ratio,scale_pos,H,hDen,and_self,true_and,and_true]

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace HermiteArithmeticTrace

private theorem step_at_Local_HermiteWindowRun (u : LiveValues) (op : Operation) (reg : ℕ) :
    (Instruction.mk op reg).step u reg = op.eval u := Function.update_self ..

private theorem step_other_Local_HermiteWindowRun (u : LiveValues) (op : Operation) (dst reg : ℕ) (h : reg ≠ dst) :
    (Instruction.mk op dst).step u reg = u reg := Function.update_of_ne h _ _


theorem window_raw_run (m p start sa zero u₂ : ℕ) (u : LiveValues) (x : ℤ)
    (hs : sa < start) (hz : zero < start) (hx : u₂ < start)
    (hScale : u sa = scale p) (hZero : u zero = 0) (hX : u u₂ = square p x) :
    let T := profileWindow (m := m) sa zero u₂ ⟨start,[]⟩
    run u T.2.code T.1 = window p x := by
  intro T
  dsimp only [T,profileWindow,constant,add,div,prod,root,neg,quotient,product,sub,clip,min,max,
    chooseBySign,multiplyConst,emit,Bind.bind,Pure.pure,StateT.bind,StateT.pure,run]
  simp (config := {maxSteps := 1000000}) (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil,
    step_at_Local_HermiteWindowRun,step_other_Local_HermiteWindowRun,Operation.eval,
    hScale,hZero,hX,min_by_difference,max_by_difference]
  unfold window upperRamp HermiteIntegerEvaluator.clip square multiply
  simp only
  ring_nf

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

namespace HermiteArithmeticTrace

private theorem step_at_Local_HermiteFinalRawRun (u : LiveValues) (op : Operation) (reg : ℕ) :
    (Instruction.mk op reg).step u reg = op.eval u := Function.update_self ..

private theorem step_other_Local_HermiteFinalRawRun (u : LiveValues) (op : Operation) (dst reg : ℕ) (h : reg ≠ dst) :
    (Instruction.mk op dst).step u reg = u reg := Function.update_of_ne h _ _

theorem threshold_raw_run {m p start sa z two lo hi window : ℕ} (i : Inputs) (u : LiveValues)
    (hs : sa < start) (hz : z < start) (htwo : two < start) (hl : lo < start)
    (hh : hi < start) (hw : window < start) (hflag : i.isLow < start)
    (hpacket : i.packetScale < start)
    (hScale : u sa = scale p) (hZero : u z = 0) (hTwo : u two = 2) :
    let T := profileThreshold (m := m) sa z two lo hi window i ⟨start,[]⟩
    let f := if u i.isLow < 0 then u lo else u hi
    let value := multiply p (u i.packetScale) (multiply p (u window) f)
    run u T.2.code T.1 = HermiteIntegerEvaluator.clip 0 (scale p-1) ((scale p+value)/2) := by
  intro T f value
  dsimp only [T,f,value,profileThreshold,add,sub,neg,constant,div,prod,product,clip,min,max,
    chooseBySign,emit,Bind.bind,StateT.bind,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil]
  simp (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,step_at_Local_HermiteFinalRawRun,step_other_Local_HermiteFinalRawRun,
    Operation.eval,hScale,hZero,hTwo,multiply,min_by_difference,max_by_difference,
    HermiteIntegerEvaluator.clip,sub_eq_add_neg]

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

namespace HermiteArithmeticTrace

theorem exact_coordinates {r p : ℕ} (hr : 3 ≤ r) (C : Constants) (i : Inputs)
    (hBound : 0 ≤ C.boundU) (hp : 1 ≤ p) :
    ExactFragment (profileCoordinates hr p C i)
      (fun n u => i.offset < n ∧ i.twiceLambda < n ∧ 0 ≤ u i.twiceLambda)
      (fun _ u vals n v =>
        let (sa,z,two,four,la,d,x,x₂) := vals
        let l := u i.twiceLambda*(scale p/2)
        let U := HermiteIntegerEvaluator.clip (-C.boundU) C.boundU
          (ratio p (u i.offset*C.gridStep) (2*squareRoot p l))
        sa < n ∧ z < n ∧ two < n ∧ four < n ∧ la < n ∧ d < n ∧ x < n ∧ x₂ < n ∧
        v sa = scale p ∧ v z = 0 ∧ v two = 2 ∧ v four = 4 ∧ v la = l ∧
        v d = squareRoot p l ∧ v x = U ∧ v x₂ = square p U) := by
  refine ExactFragment.fragment (appends_coordinates r p hr C i) (fresh_coordinates r p hr C i) ?_
  intro n u h T
  have E := coordinates_raw_run r p n hr C i u h.1 h.2.1 h.2.2 hBound hp
  change n < n+23 ∧ n+1 < n+23 ∧ n+2 < n+23 ∧ n+3 < n+23 ∧
    n+5 < n+23 ∧ n+7 < n+23 ∧ n+20 < n+23 ∧ n+22 < n+23 ∧ _
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,E⟩

theorem exact_window {m p sa z x₂ : ℕ} :
    ExactFragment (profileWindow (m := m) sa z x₂)
      (fun n u => sa < n ∧ z < n ∧ x₂ < n ∧ u sa = scale p ∧ u z = 0 ∧
        ∃ x, u x₂ = square p x)
      (fun _ u a n v => a < n ∧ ∀ x, u x₂ = square p x → v a = window p x) := by
  refine ExactFragment.fragment (appends_profile_window sa z x₂) (fresh_profile_window sa z x₂) ?_
  intro n u h T
  obtain ⟨hs,hz,hx,hS,hZ,_⟩ := h
  refine ⟨?_,fun x hX => window_raw_run m p n sa z x₂ u x hs hz hx hS hZ hX⟩
  change n+30 < n+31
  omega

theorem exact_profile_threshold {m p sa z two lo hi window : ℕ} (i : Inputs) :
    ExactFragment (profileThreshold (m := m) sa z two lo hi window i)
      (fun n u => sa < n ∧ z < n ∧ two < n ∧ lo < n ∧ hi < n ∧ window < n ∧
        i.isLow < n ∧ i.packetScale < n ∧ u sa = scale p ∧ u z = 0 ∧ u two = 2)
      (fun _ u a n v =>
        let f := if u i.isLow < 0 then u lo else u hi
        let value := multiply p (u i.packetScale) (multiply p (u window) f)
        a < n ∧ v a = HermiteIntegerEvaluator.clip 0 (scale p-1) ((scale p+value)/2)) := by
  refine ExactFragment.fragment (appends_profile_threshold sa z two lo hi window i)
    (fresh_profile_threshold sa z two lo hi window i) ?_
  intro n u h T
  obtain ⟨hs,hz,htwo,hl,hh,hw,hf,hp,hS,hZ,hT⟩ := h
  refine ⟨?_,threshold_raw_run i u hs hz htwo hl hh hw hf hp hS hZ hT⟩
  change n+15 < n+16
  omega

end HermiteArithmeticTrace


open HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false

namespace HermiteArithmeticTrace

theorem profile_low_factored {m : ℕ} (sa zero lam u u₂ : ℕ) (C : Constants) (i : Inputs) :
    profileLow (m := m) sa zero lam u u₂ C i = (do
      let exponent ← lowPrelude sa zero lam u₂ i.isLow C
      let exp ← hornerConstants sa exponent C.expCoefficients
      let polynomial ← hornerFromWires sa u i.lowCoefficients
      product sa polynomial exp) := rfl

theorem profile_phase_factored {r : ℕ} (hr : 3 ≤ r) (sa two u u₂ lam : ℕ) (C : Constants) :
    profilePhase hr sa two u u₂ lam C = (do
      let (g,t,t₂) ← phasePrelude hr sa u u₂
      let poly ← hornerConstants sa t₂ C.arctanCoefficients
      let θ ← phasePostlude sa two u g lam t poly
      pure (g,θ)) := rfl

theorem profile_high_factored {r : ℕ} (hr : 3 ≤ r) (sa two four θ d g : ℕ)
    (C : Constants) (i : Inputs) :
    profileHigh hr sa two four θ d g C i = (do
      let (v,t) ← trigPrelude sa two four θ C
      let cos ← hornerConstants sa t C.cosCoefficients
      let sin ← hornerConstants sa t C.sinCoefficients
      highPostlude hr sa v cos sin d g i.isOdd i.isNegative) := rfl

theorem decoded_unit_implies_word_bound (p : ℕ) (x : ℤ)
    (hx : |decode p x| ≤ 1) : x.natAbs ≤ (scale p).natAbs := by
  have P : (0:ℝ) < scale p := by exact_mod_cast scale_pos p
  have A : |(x:ℝ)| ≤ scale p := by
    unfold decode at hx
    rw [abs_div,abs_of_pos P] at hx
    simpa only [one_mul] using (div_le_iff₀ P).mp hx
  have h : |x| ≤ scale p := by exact_mod_cast A
  have H : ((x.natAbs:ℕ):ℤ) ≤ ((scale p).natAbs:ℤ) := by
    simpa only [Int.natCast_natAbs,abs_of_pos (scale_pos p)] using h
  exact_mod_cast H

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false

namespace HermiteArithmeticTrace

theorem exact_constant_map {m : ℕ} (as : List ℤ) :
    ExactFragment (as.mapM (constant (m := m)))
      (fun _ _ => True)
      (fun _ _ xs n v => (∀ j ∈ xs, j < n) ∧ xs.map v = as) := by
  induction as with
  | nil =>
    intro s u before h
    refine ⟨le_rfl,⟨?_,rfl⟩,fun _ _ => rfl⟩
    change ∀ j ∈ ([] : List ℕ), j < s.next
    simp
  | cons a as ih =>
    rw [List.mapM_cons]
    intro s u before h
    let T := constant (m := m) a s
    let V := (as.mapM (constant (m := m))) T.2
    have H := (Executes.emit (m := m) (.constant a)) s u trivial
    have J := ih T.2 u trivial
    change s.next ≤ V.2.next ∧ ((∀ j ∈ T.1::V.1, j < V.2.next) ∧
      (T.1::V.1).map (run u V.2.code) = a::as) ∧ _
    refine ⟨H.1.trans J.1,⟨?_,?_⟩,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with h|h
      · exact h ▸ H.2.1.trans_le J.1
      · exact J.2.1.1 j h
    · have hOut : run u V.2.code T.1 = a :=
        (J.2.2 T.1 H.2.1).trans H.2.2.1
      have hList : V.1.map (run u V.2.code) = as := J.2.1.2
      rw [List.map_cons,hOut,hList]
    · intro j hj
      exact (J.2.2 j (hj.trans_le H.1)).trans (H.2.2.2 j hj)

theorem exact_horner_constants {m : ℕ} (p sa t : ℕ) (as : List ℤ) :
    ExactFragment (hornerConstants (m := m) sa t as)
      (fun n u => sa < n ∧ t < n ∧ u sa = scale p)
      (fun _ u a n v => a < n ∧ v a = horner p (u t) as) := by
  unfold hornerConstants
  refine ExactFragment.bind (exact_constant_map as)
    (fun cs => ExactFragment.of_executes (Executes.horner p sa t cs)) ?_ ?_ ?_
  · intro n u h
    trivial
  · intro n u cs n' v h hn hc hv
    exact ⟨h.1.trans_le hn,h.2.1.trans_le hn,hc.1,(hv sa h.1).trans h.2.2⟩
  · intro n u cs n' v a n'' w h hn hm hc ha hv hw
    exact ⟨ha.1,by rw [ha.2,hv t h.2.1,hc.2]⟩

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

namespace HermiteArithmeticTrace

theorem exact_low_prelude {m p sa z lam u₂ flag : ℕ} (C : Constants)
    (hD : 0 < C.lowExpScale) :
    ExactFragment (lowPrelude (m := m) sa z lam u₂ flag C)
      (fun start u => sa < start ∧ z < start ∧ lam < start ∧ u₂ < start ∧ flag < start ∧
        u sa = scale p ∧ u z = 0)
      (fun _ u a n v => a < n ∧
        v a = -multiply p (if u flag < 0 then u lam else 0) (u u₂)/C.lowExpScale) := by
  refine ExactFragment.fragment ?_ ?_ ?_
  · exact Appends.bind (appends_select flag lam z) (fun l =>
      Appends.bind (appends_product sa l u₂) (fun e =>
      Appends.bind (appends_neg e) (fun ne =>
      Appends.bind (appends_constant C.lowExpScale) (fun d => appends_div ne d))))
  · exact Fresh.bind (fresh_select flag lam z) (fun l =>
      Fresh.bind (fresh_product sa l u₂) (fun e =>
      Fresh.bind (fresh_neg e) (fun ne =>
      Fresh.bind (fresh_constant C.lowExpScale) (fun d => fresh_div ne d))))
  · intro start u h T
    obtain ⟨hs,hz,hl,hx,hf,hScale,hZero⟩ := h
    refine ⟨?_,(low_prelude_run u C hs hz hl hx hf hScale hZero hD).1⟩
    change start+5 < start+6
    omega

theorem exact_profile_low {m p sa z lam x x₂ : ℕ} (C : Constants) (i : Inputs)
    (hD : 0 < C.lowExpScale) :
    ExactFragment (profileLow (m := m) sa z lam x x₂ C i)
      (fun n u => sa < n ∧ z < n ∧ lam < n ∧ x < n ∧ x₂ < n ∧ i.isLow < n ∧
        u sa = scale p ∧ u z = 0 ∧ ∀ j ∈ i.lowCoefficients, j < n)
      (fun _ u a n v =>
        let exponent := -multiply p (if u i.isLow < 0 then u lam else 0) (u x₂)/C.lowExpScale
        a < n ∧ v a = multiply p (horner p (u x) (i.lowCoefficients.map u))
          (horner p exponent C.expCoefficients)) := by
  rw [profile_low_factored]
  intro s initial before h
  obtain ⟨hs,hz,hl,hx,hx₂,hf,hS,hZ,hCoeff⟩ := h
  let L := lowPrelude (m := m) sa z lam x₂ i.isLow C s
  let vL := run initial L.2.code
  have HL := exact_low_prelude (m := m) (p := p) (sa := sa) (z := z) (lam := lam)
    (u₂ := x₂) (flag := i.isLow) C hD s initial ⟨hs,hz,hl,hx₂,hf,hS,hZ⟩
  let E := hornerConstants sa L.1 C.expCoefficients L.2
  let vE := run initial E.2.code
  have HE := exact_horner_constants (m := m) p sa L.1 C.expCoefficients L.2 initial
    ⟨hs.trans_le HL.1,HL.2.1.1,(HL.2.2 sa hs).trans hS⟩
  let P := hornerFromWires sa x i.lowCoefficients E.2
  let vP := run initial P.2.code
  have leE := HL.1.trans HE.1
  have keepE (j : ℕ) (hj : j < s.next) : vE j = before j :=
    (HE.2.2 j (hj.trans_le HL.1)).trans (HL.2.2 j hj)
  have HP := Executes.horner (m := m) p sa x i.lowCoefficients E.2 initial
    ⟨hs.trans_le leE,hx.trans_le leE,fun j hj => (hCoeff j hj).trans_le leE,(keepE sa hs).trans hS⟩
  let T := product sa P.1 E.1 P.2
  have HT := Executes.product (m := m) sa P.1 E.1 P.2 initial (hs.trans_le (leE.trans HP.1))
  have hC : i.lowCoefficients.map vE = i.lowCoefficients.map before :=
    List.map_congr_left (fun j hj => keepE j (hCoeff j hj))
  have eL : vL L.1 = -multiply p (if before i.isLow < 0 then before lam else 0)
      (before x₂)/C.lowExpScale := HL.2.1.2
  have eE : vP E.1 = horner p (vL L.1) C.expCoefficients :=
    (HP.2.2.2 _ HE.2.1.1).trans HE.2.1.2
  change s.next ≤ T.2.next ∧ _ ∧ _
  refine ⟨leE.trans (HP.1.trans HT.1),⟨HT.2.1,?_⟩,?_⟩
  · have eP : vP P.1 = horner p (vE x) (i.lowCoefficients.map vE) := HP.2.2.1
    have eS : vP sa = scale p := (HP.2.2.2 sa (hs.trans_le leE)).trans ((keepE sa hs).trans hS)
    have hT : run initial T.2.code T.1 = (vP P.1*vP E.1)/vP sa := HT.2.2.1
    change run initial T.2.code T.1 = _
    rw [hT,eP,eE,eS,keepE x hx,hC,eL]
    rfl
  · intro j hj
    exact (HT.2.2.2 j (hj.trans_le (leE.trans HP.1))).trans
      ((HP.2.2.2 j (hj.trans_le leE)).trans (keepE j hj))

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

namespace HermiteArithmeticTrace


theorem exact_phase_prelude {r p sa x x₂ : ℕ} (hr : 3 ≤ r) :
    ExactFragment (phasePrelude hr sa x x₂)
      (fun n u => sa < n ∧ x < n ∧ x₂ < n ∧ u sa = scale p ∧
        u x₂ = square p (u x) ∧ 0 ≤ scale p-square p (u x))
      (fun _ u vals n v =>
        let (g,t,t₂) := vals
        let G := squareRoot p (scale p-square p (u x))
        let T := ratio p (u x) (scale p+G)
        g < n ∧ t < n ∧ t₂ < n ∧ v g = G ∧ v t = T ∧ v t₂ = square p T) := by
  refine ExactFragment.fragment ?_ ?_ ?_
  · unfold phasePrelude
    repeat first
      | exact appends_constant _
      | exact appends_add _ _
      | exact appends_sub _ _
      | exact appends_neg _
      | exact appends_prod _ _
      | exact appends_div _ _
      | exact appends_root _ _
      | exact appends_product _ _ _
      | exact appends_quotient _ _ _
      | exact appends_select _ _ _
      | exact Appends.pure _
      | exact fresh_constant _
      | exact fresh_add _ _
      | exact fresh_sub _ _
      | exact fresh_neg _
      | exact fresh_prod _ _
      | exact fresh_div _ _
      | exact fresh_root _ _
      | exact fresh_product _ _ _
      | exact fresh_quotient _ _ _
      | exact fresh_select _ _ _
      | exact Fresh.pure _
      | apply Appends.bind
      | apply Fresh.bind
      | intro reg
  · unfold phasePrelude
    repeat first
      | exact appends_constant _
      | exact appends_add _ _
      | exact appends_sub _ _
      | exact appends_neg _
      | exact appends_prod _ _
      | exact appends_div _ _
      | exact appends_root _ _
      | exact appends_product _ _ _
      | exact appends_quotient _ _ _
      | exact appends_select _ _ _
      | exact Appends.pure _
      | exact fresh_constant _
      | exact fresh_add _ _
      | exact fresh_sub _ _
      | exact fresh_neg _
      | exact fresh_prod _ _
      | exact fresh_div _ _
      | exact fresh_root _ _
      | exact fresh_product _ _ _
      | exact fresh_quotient _ _ _
      | exact fresh_select _ _ _
      | exact Fresh.pure _
      | apply Appends.bind
      | apply Fresh.bind
      | intro reg
  · intro start u h T
    obtain ⟨hs,hx,hx₂,hS,hX,hRad⟩ := h
    obtain ⟨hg,ht,ht₂,_⟩ := phase_prelude_run r p start sa x x₂ hr u hs hx hx₂ hS hX hRad
    change start+3 < start+9 ∧ start+6 < start+9 ∧ start+8 < start+9 ∧ _
    exact ⟨by omega,by omega,by omega,hg,ht,ht₂⟩

theorem exact_phase_postlude {m p sa two x g lam t polynomial : ℕ} :
    ExactFragment (phasePostlude (m := m) sa two x g lam t polynomial)
      (fun n u => sa < n ∧ two < n ∧ x < n ∧ g < n ∧ lam < n ∧ t < n ∧ polynomial < n ∧
        u sa = scale p ∧ u two = 2)
      (fun _ u a n v => a < n ∧ v a = multiply p (u lam)
        (multiply p (u x) (u g) + 2*multiply p (u t) (u polynomial))) := by
  refine ExactFragment.fragment ?_ ?_ ?_
  · unfold phasePostlude
    repeat first
      | exact appends_constant _
      | exact appends_add _ _
      | exact appends_sub _ _
      | exact appends_neg _
      | exact appends_prod _ _
      | exact appends_div _ _
      | exact appends_root _ _
      | exact appends_product _ _ _
      | exact appends_quotient _ _ _
      | exact appends_select _ _ _
      | exact Appends.pure _
      | exact fresh_constant _
      | exact fresh_add _ _
      | exact fresh_sub _ _
      | exact fresh_neg _
      | exact fresh_prod _ _
      | exact fresh_div _ _
      | exact fresh_root _ _
      | exact fresh_product _ _ _
      | exact fresh_quotient _ _ _
      | exact fresh_select _ _ _
      | exact Fresh.pure _
      | apply Appends.bind
      | apply Fresh.bind
      | intro reg
  · unfold phasePostlude
    repeat first
      | exact appends_constant _
      | exact appends_add _ _
      | exact appends_sub _ _
      | exact appends_neg _
      | exact appends_prod _ _
      | exact appends_div _ _
      | exact appends_root _ _
      | exact appends_product _ _ _
      | exact appends_quotient _ _ _
      | exact appends_select _ _ _
      | exact Appends.pure _
      | exact fresh_constant _
      | exact fresh_add _ _
      | exact fresh_sub _ _
      | exact fresh_neg _
      | exact fresh_prod _ _
      | exact fresh_div _ _
      | exact fresh_root _ _
      | exact fresh_product _ _ _
      | exact fresh_quotient _ _ _
      | exact fresh_select _ _ _
      | exact Fresh.pure _
      | apply Appends.bind
      | apply Fresh.bind
      | intro reg
  · intro start u h T
    obtain ⟨hs,hTwo,hx,hg,hl,ht,hpoly,hS,hT⟩ := h
    refine ⟨?_,(phase_postlude_run u hs hTwo hx hg hl ht hpoly hS hT).1⟩
    change start+7 < start+8
    omega

theorem exact_trig_prelude {m p sa two four θ : ℕ} (C : Constants) (hP : 0 < C.period) :
    ExactFragment (trigPrelude (m := m) sa two four θ C)
      (fun n u => sa < n ∧ two < n ∧ four < n ∧ θ < n ∧ u sa = scale p ∧ u two = 2 ∧ u four = 4)
      (fun _ u pair n v =>
        let a := phaseReduce (u θ) C.period/4
        pair.1 < n ∧ pair.2 < n ∧ v pair.1 = a ∧ v pair.2 = square p a) := by
  refine ExactFragment.fragment ?_ ?_ ?_
  · unfold trigPrelude
    repeat first
      | exact appends_constant _
      | exact appends_add _ _
      | exact appends_sub _ _
      | exact appends_neg _
      | exact appends_prod _ _
      | exact appends_div _ _
      | exact appends_root _ _
      | exact appends_product _ _ _
      | exact appends_quotient _ _ _
      | exact appends_select _ _ _
      | exact Appends.pure _
      | exact fresh_constant _
      | exact fresh_add _ _
      | exact fresh_sub _ _
      | exact fresh_neg _
      | exact fresh_prod _ _
      | exact fresh_div _ _
      | exact fresh_root _ _
      | exact fresh_product _ _ _
      | exact fresh_quotient _ _ _
      | exact fresh_select _ _ _
      | exact Fresh.pure _
      | apply Appends.bind
      | apply Fresh.bind
      | intro reg
  · unfold trigPrelude
    repeat first
      | exact appends_constant _
      | exact appends_add _ _
      | exact appends_sub _ _
      | exact appends_neg _
      | exact appends_prod _ _
      | exact appends_div _ _
      | exact appends_root _ _
      | exact appends_product _ _ _
      | exact appends_quotient _ _ _
      | exact appends_select _ _ _
      | exact Appends.pure _
      | exact fresh_constant _
      | exact fresh_add _ _
      | exact fresh_sub _ _
      | exact fresh_neg _
      | exact fresh_prod _ _
      | exact fresh_div _ _
      | exact fresh_root _ _
      | exact fresh_product _ _ _
      | exact fresh_quotient _ _ _
      | exact fresh_select _ _ _
      | exact Fresh.pure _
      | apply Appends.bind
      | apply Fresh.bind
      | intro reg
  · intro start u h T
    obtain ⟨hs,ht,hf,hθ,hS,hT,hF⟩ := h
    obtain ⟨ha,hb,_⟩ := trig_prelude_run m p start sa two four θ u C hs ht hf hθ hS hT hF hP
    change start+8 < start+11 ∧ start+10 < start+11 ∧ _
    exact ⟨by omega,by omega,ha,hb⟩

theorem exact_high_postlude {r p sa arg cos sin d g odd polarity : ℕ} (hr : 3 ≤ r) :
    ExactFragment (highPostlude hr sa arg cos sin d g odd polarity)
      (fun n u => sa < n ∧ arg < n ∧ cos < n ∧ sin < n ∧ d < n ∧ g < n ∧
        odd < n ∧ polarity < n ∧ u sa = scale p ∧
        0 ≤ multiply p (u d) (u g) ∧ 0 < squareRoot p (multiply p (u d) (u g)))
      (fun _ u a n v =>
        let f := if u odd < 0 then multiply p (u arg) (u sin) else u cos
        let signed := if u polarity < 0 then -f else f
        a < n ∧ v a = ratio p signed (squareRoot p (multiply p (u d) (u g)))) := by
  refine ExactFragment.fragment ?_ ?_ ?_
  · unfold highPostlude
    repeat first
      | exact appends_constant _
      | exact appends_add _ _
      | exact appends_sub _ _
      | exact appends_neg _
      | exact appends_prod _ _
      | exact appends_div _ _
      | exact appends_root _ _
      | exact appends_product _ _ _
      | exact appends_quotient _ _ _
      | exact appends_select _ _ _
      | exact Appends.pure _
      | exact fresh_constant _
      | exact fresh_add _ _
      | exact fresh_sub _ _
      | exact fresh_neg _
      | exact fresh_prod _ _
      | exact fresh_div _ _
      | exact fresh_root _ _
      | exact fresh_product _ _ _
      | exact fresh_quotient _ _ _
      | exact fresh_select _ _ _
      | exact Fresh.pure _
      | apply Appends.bind
      | apply Fresh.bind
      | intro reg
  · unfold highPostlude
    repeat first
      | exact appends_constant _
      | exact appends_add _ _
      | exact appends_sub _ _
      | exact appends_neg _
      | exact appends_prod _ _
      | exact appends_div _ _
      | exact appends_root _ _
      | exact appends_product _ _ _
      | exact appends_quotient _ _ _
      | exact appends_select _ _ _
      | exact Appends.pure _
      | exact fresh_constant _
      | exact fresh_add _ _
      | exact fresh_sub _ _
      | exact fresh_neg _
      | exact fresh_prod _ _
      | exact fresh_div _ _
      | exact fresh_root _ _
      | exact fresh_product _ _ _
      | exact fresh_quotient _ _ _
      | exact fresh_select _ _ _
      | exact Fresh.pure _
      | apply Appends.bind
      | apply Fresh.bind
      | intro reg
  · intro start u h T
    obtain ⟨hs,harg,hc,hsi,hd,hg,ho,hpol,hS,hRad,hDen⟩ := h
    refine ⟨?_,(high_postlude_run hr u hs harg hc hsi hd hg ho hpol hS hRad hDen).1⟩
    change start+10 < start+11
    omega

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

namespace HermiteArithmeticTrace

theorem exact_profile_phase {r p : ℕ} (hr : 3 ≤ r) (sa two x x₂ lam : ℕ) (C : Constants) :
    ExactFragment (profilePhase hr sa two x x₂ lam C)
      (fun n u => sa < n ∧ two < n ∧ x < n ∧ x₂ < n ∧ lam < n ∧
        u sa = scale p ∧ u two = 2 ∧ u x₂ = square p (u x) ∧ 0 ≤ scale p-square p (u x))
      (fun _ u a n v =>
        let g := squareRoot p (scale p-square p (u x))
        let t := ratio p (u x) (scale p+g)
        let θ := multiply p (u lam) (multiply p (u x) g + 2*arctanWord p C t)
        a.1 < n ∧ a.2 < n ∧ v a.1 = g ∧ v a.2 = θ) := by
  rw [profile_phase_factored]
  intro s initial before h
  obtain ⟨hs,htwo,hx,hx₂,hl,hS,hTwo,hX,hRad⟩ := h
  let G := phasePrelude hr sa x x₂ s
  let vG := run initial G.2.code
  let g := G.1.1
  let t := G.1.2.1
  let t₂ := G.1.2.2
  have HG := exact_phase_prelude (p := p) hr s initial ⟨hs,hx,hx₂,hS,hX,hRad⟩
  have hGV : g < G.2.next ∧ t < G.2.next ∧ t₂ < G.2.next ∧
      vG g = squareRoot p (scale p-square p (before x)) ∧
      vG t = ratio p (before x) (scale p+squareRoot p (scale p-square p (before x))) ∧
      vG t₂ = square p (ratio p (before x) (scale p+squareRoot p (scale p-square p (before x)))) :=
    HG.2.1
  obtain ⟨hg,ht,ht₂,eG,eT,eT₂⟩ := hGV
  let P := hornerConstants sa t₂ C.arctanCoefficients G.2
  let vP := run initial P.2.code
  have HP := exact_horner_constants (m := r*2) p sa t₂ C.arctanCoefficients G.2 initial
    ⟨hs.trans_le HG.1,ht₂,(HG.2.2 sa hs).trans hS⟩
  have leP := HG.1.trans HP.1
  have keepP (j : ℕ) (hj : j < s.next) : vP j = before j :=
    (HP.2.2 j (hj.trans_le HG.1)).trans (HG.2.2 j hj)
  have egP : vP g = vG g := HP.2.2 g hg
  have etP : vP t = vG t := HP.2.2 t ht
  have epP : vP P.1 = horner p (vG t₂) C.arctanCoefficients := HP.2.1.2
  let T := phasePostlude sa two x g lam t P.1 P.2
  have HT := exact_phase_postlude (m := r*2) (p := p) (sa := sa) (two := two) (x := x)
    (g := g) (lam := lam) (t := t) (polynomial := P.1) P.2 initial
    ⟨hs.trans_le leP,htwo.trans_le leP,hx.trans_le leP,hg.trans_le HP.1,hl.trans_le leP,ht.trans_le HP.1,
      HP.2.1.1,(keepP sa hs).trans hS,(keepP two htwo).trans hTwo⟩
  change s.next ≤ T.2.next ∧ (g < T.2.next ∧ T.1 < T.2.next ∧
    run initial T.2.code g = _ ∧ run initial T.2.code T.1 = _) ∧ _
  refine ⟨leP.trans HT.1,⟨hg.trans_le (HP.1.trans HT.1),HT.2.1.1,?_,?_⟩,?_⟩
  · exact (HT.2.2 g (hg.trans_le HP.1)).trans (egP.trans eG)
  · have H : run initial T.2.code T.1 = multiply p (vP lam)
      (multiply p (vP x) (vP g) + 2*multiply p (vP t) (vP P.1)) := HT.2.1.2
    rw [H,keepP lam hl,keepP x hx,egP,etP,epP,eG,eT,eT₂]
    rfl
  · intro j hj
    exact (HT.2.2 j (hj.trans_le leP)).trans (keepP j hj)

theorem exact_profile_high {r p : ℕ} (hr : 3 ≤ r) (sa two four θ d g : ℕ)
    (C : Constants) (i : Inputs) (hPeriod : 0 < C.period) :
    ExactFragment (profileHigh hr sa two four θ d g C i)
      (fun n u => sa < n ∧ two < n ∧ four < n ∧ θ < n ∧ d < n ∧ g < n ∧
        i.isOdd < n ∧ i.isNegative < n ∧ u sa = scale p ∧ u two = 2 ∧ u four = 4 ∧
        0 ≤ multiply p (u d) (u g) ∧ 0 < squareRoot p (multiply p (u d) (u g)))
      (fun _ u a n v =>
        let arg := phaseReduce (u θ) C.period/4
        let t := square p arg
        let f := if u i.isOdd < 0 then multiply p arg (horner p t C.sinCoefficients)
          else horner p t C.cosCoefficients
        let signed := if u i.isNegative < 0 then -f else f
        a < n ∧ v a = ratio p signed (squareRoot p (multiply p (u d) (u g)))) := by
  rw [profile_high_factored]
  intro s initial before h
  obtain ⟨hs,htwo,hfour,hθ,hd,hg,ho,hpol,hS,hTwo,hFour,hRad,hDen⟩ := h
  let A := trigPrelude (m := r*2) sa two four θ C s
  let vA := run initial A.2.code
  let va := A.1.1
  let ta := A.1.2
  have HA := exact_trig_prelude (m := r*2) (p := p) C hPeriod s initial
    ⟨hs,htwo,hfour,hθ,hS,hTwo,hFour⟩
  have ha := HA.2.1.1
  have ht := HA.2.1.2.1
  let P := hornerConstants sa ta C.cosCoefficients A.2
  let vP := run initial P.2.code
  have HP := exact_horner_constants (m := r*2) p sa ta C.cosCoefficients A.2 initial
    ⟨hs.trans_le HA.1,ht,(HA.2.2 sa hs).trans hS⟩
  have leP := HA.1.trans HP.1
  have keepP (j : ℕ) (hj : j < s.next) : vP j = before j :=
    (HP.2.2 j (hj.trans_le HA.1)).trans (HA.2.2 j hj)
  let Q := hornerConstants sa ta C.sinCoefficients P.2
  let vQ := run initial Q.2.code
  have HQ := exact_horner_constants (m := r*2) p sa ta C.sinCoefficients P.2 initial
    ⟨hs.trans_le leP,ht.trans_le HP.1,(keepP sa hs).trans hS⟩
  have leQ := leP.trans HQ.1
  have keepQ (j : ℕ) (hj : j < s.next) : vQ j = before j :=
    (HQ.2.2 j (hj.trans_le leP)).trans (keepP j hj)
  let T := highPostlude hr sa va P.1 Q.1 d g i.isOdd i.isNegative Q.2
  have HT := exact_high_postlude (p := p) (sa := sa) (arg := va) (cos := P.1) (sin := Q.1)
    (d := d) (g := g) (odd := i.isOdd) (polarity := i.isNegative) hr Q.2 initial
    ⟨hs.trans_le leQ,ha.trans_le (HP.1.trans HQ.1),HP.2.1.1.trans_le HQ.1,HQ.2.1.1,
      hd.trans_le leQ,hg.trans_le leQ,ho.trans_le leQ,hpol.trans_le leQ,(keepQ sa hs).trans hS,
      by
        change 0 ≤ multiply p (vQ d) (vQ g)
        simpa only [keepQ d hd,keepQ g hg] using hRad,
      by
        change 0 < squareRoot p (multiply p (vQ d) (vQ g))
        simpa only [keepQ d hd,keepQ g hg] using hDen⟩
  change s.next ≤ T.2.next ∧ (T.1 < T.2.next ∧ run initial T.2.code T.1 = _) ∧ _
  refine ⟨leQ.trans HT.1,⟨HT.2.1.1,?_⟩,?_⟩
  · have E1 : vQ va = phaseReduce (before θ) C.period/4 :=
      (HQ.2.2 va (ha.trans_le HP.1)).trans ((HP.2.2 va ha).trans HA.2.1.2.2.1)
    have E2 : vP ta = square p (phaseReduce (before θ) C.period/4) :=
      (HP.2.2 ta ht).trans HA.2.1.2.2.2
    have E3 : vQ P.1 = horner p (vA ta) C.cosCoefficients :=
      (HQ.2.2 P.1 HP.2.1.1).trans HP.2.1.2
    have E4 : vQ Q.1 = horner p (vP ta) C.sinCoefficients := HQ.2.1.2
    have E5 : vA ta = square p (phaseReduce (before θ) C.period/4) := HA.2.1.2.2.2
    have Out := HT.2.1.2
    change run initial T.2.code T.1 =
      ratio p (if vQ i.isNegative < 0 then
        -(if vQ i.isOdd < 0 then multiply p (vQ va) (vQ Q.1) else vQ P.1)
        else if vQ i.isOdd < 0 then multiply p (vQ va) (vQ Q.1) else vQ P.1)
        (squareRoot p (multiply p (vQ d) (vQ g))) at Out
    simpa only [E1,E2,E3,E4,E5,keepQ i.isOdd ho,keepQ i.isNegative hpol,keepQ d hd,keepQ g hg] using Out
  · intro j hj
    exact (HT.2.2 j (hj.trans_le leQ)).trans (keepQ j hj)

end HermiteArithmeticTrace


set_option autoImplicit false
set_option linter.all false

namespace HermiteIntegerEvaluator

private theorem floor_sqrt_at_least (p : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b*b ≤ a*scale p) : b ≤ squareRoot p a := by
  have H (v : ℤ) (hv : 0 ≤ v) : (v.toNat:ℤ) = v := Int.toNat_of_nonneg hv
  have E : b.toNat*b.toNat ≤ a.toNat*(scale p).toNat := by
    exact_mod_cast (show (b.toNat:ℤ)*(b.toNat:ℤ) ≤ (a.toNat:ℤ)*((scale p).toNat:ℤ) by
      simpa only [H b hb,H a ha,H (scale p) (scale_pos p).le] using h)
  have J : b.toNat ≤ Nat.sqrt (a.toNat*(scale p).toNat) := Nat.le_sqrt.mpr E
  have J' : (b.toNat:ℤ) ≤ (Nat.sqrt (a.toNat*(scale p).toNat):ℤ) := by exact_mod_cast J
  simpa only [squareRoot,H b hb] using J'

theorem simple_profile_word_domains (p q n K k : ℕ) (γ : ℝ) (x : ℤ)
    (hp : 2 ≤ p) (hε : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let C := constants q p n K γ
    let lam :=  (2*(k:ℤ)+1)*(scale p/2)
    let d := squareRoot p lam
    let u := clip (-C.boundU) C.boundU x
    let rad := scale p-square p u
    let g := squareRoot p rad
    let w := multiply p d g
    0 ≤ C.boundU ∧ 0 < C.period ∧ 0 ≤ rad ∧ 0 ≤ w ∧ 0 < squareRoot p w := by
  intro C lam d u rad g w
  let Q := scale p
  let s := scale (p-2)
  have hQ : 0 < Q := scale_pos p
  have hQreal : (0:ℝ) < Q := by exact_mod_cast hQ
  have hQs : Q = 4*s := by
    change (2:ℤ)^p = 4*2^(p-2)
    nth_rw 1 [show p = 2+(p-2) by omega]
    rw [pow_add]
    norm_num
  have hQ100 : (100:ℤ) ≤ Q := by
    have H := (inv_le_comm₀ hQreal (by norm_num : (0:ℝ) < 1/100)).mp hε
    norm_num at H
    exact_mod_cast H
  have hS : 25 ≤ s := by omega
  have hB : 0 ≤ C.boundU := by
    change 0 ≤ ⌊(Q:ℝ)*(9/10)⌋
    exact Int.floor_nonneg.mpr (by positivity)
  have hP : 0 < C.period := by
    change 0 < ⌊(Q:ℝ)*(2*Real.pi)⌋
    have HQ : (100:ℝ) ≤ Q := by exact_mod_cast hQ100
    have H := mul_le_mul HQ (show (6:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
      (by norm_num) hQreal.le
    exact Int.lt_floor_iff.mpr (by norm_num; linarith)
  have hB' : 10*C.boundU ≤ 9*Q := by
    have H := Int.floor_le ((Q:ℝ)*(9/10))
    change (C.boundU:ℝ) ≤ _ at H
    have W : 10*(C.boundU:ℝ) ≤ 9*(Q:ℝ) := by linarith
    exact_mod_cast W
  have hU : |u| ≤ C.boundU := abs_le.mpr (clip_bounds _ _ _ (by omega))
  have hU2 : 100*(u*u) ≤ 81*(Q*Q) := by
    have H : 10*|u| ≤ 9*Q := by omega
    have H' := mul_le_mul H H (show 0 ≤ 10*|u| by positivity) (show 0 ≤ 9*Q by positivity)
    have E : |u| * |u| = u*u := by
      rw [← abs_mul,abs_of_nonneg (mul_self_nonneg _)]
    nlinarith only [H',E,show (10*|u|)*(10*|u|)=100*(|u| * |u|) by ring]
  have hFloor : square p u*Q ≤ u*u := Int.ediv_mul_le _ hQ.ne'
  have rG : s*s ≤ rad*Q := by
    change s*s ≤ (Q-square p u)*Q
    have E : Q*Q = 16*(s*s) := by rw [hQs]; ring
    nlinarith only [hFloor,hU2,E]
  have hRad : 0 ≤ rad := by
    by_contra H
    exact (not_lt_of_ge ((mul_self_nonneg s).trans rG)) (mul_neg_of_neg_of_pos (lt_of_not_ge H) hQ)
  have gg : s ≤ g := floor_sqrt_at_least p hRad (by omega) rG
  have hHalf : Q/2 = 2*s := by omega
  have hLam : 2*s ≤ lam := by
    change 2*s ≤ (2*(k:ℤ)+1)*(Q/2)
    rw [hHalf]
    have H : 1 ≤ 2*(k:ℤ)+1 := by omega
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H (show 0 ≤ 2*s by omega)
  have dd : 2*s ≤ d :=
    floor_sqrt_at_least p (by omega : 0 ≤ lam) (by omega : 0 ≤ 2*s) (by
      change (2*s)*(2*s) ≤ lam*Q
      have H := mul_le_mul_of_nonneg_right hLam hQ.le
      rw [hQs] at H
      nlinarith [mul_self_nonneg s])
  have hw : 1 ≤ w := by
    apply Int.le_ediv_of_mul_le hQ
    rw [one_mul,hQs]
    have H := mul_le_mul dd gg (show 0 ≤ s by omega) (show 0 ≤ d by omega)
    have J := mul_le_mul_of_nonneg_left (show 2 ≤ s by omega) (show 0 ≤ 2*s by omega)
    nlinarith
  exact ⟨hB,hP,hRad,by omega,lt_of_lt_of_le (by decide)
    (floor_sqrt_at_least p (by omega : 0 ≤ w) (by decide : (0:ℤ) ≤ 1) (by
      have H := mul_le_mul hw (show 1 ≤ Q by omega) (by decide : (0:ℤ) ≤ 1) (by omega : 0 ≤ w)
      simpa only [mul_one] using H))⟩

end HermiteIntegerEvaluator


set_option autoImplicit false

namespace HermiteIntegerEvaluator

theorem horner_append_zeros (p : ℕ) (u : ℤ) (as : List ℤ) (n : ℕ) :
    horner p u (as ++ List.replicate n 0) = horner p u as := by
  have H (N : ℕ) : horner p u (List.replicate N 0) = 0 := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [List.replicate_succ,horner,ih]
      simp [multiply]
  induction as with
  | nil => exact H n
  | cons a as ih => simp only [List.cons_append,horner,ih]

theorem list_getD_pad (as : List ℤ) (n : ℕ) (h : as.length ≤ n) :
    (List.range n).map (fun j => as.getD j 0) = as ++ List.replicate (n-as.length) 0 := by
  apply List.ext_get
  · simp [Nat.add_sub_of_le h]
  · intro j hj hj'
    rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_map,List.getElem_range]
    by_cases H : j < as.length
    · rw [List.getElem_append_left H,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem H]
      rfl
    · rw [List.getElem_append_right (Nat.le_of_not_gt H),List.getElem_replicate,
        List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt H)]
      rfl

theorem horner_tag_coefficients (p n : ℕ) (u : ℤ) (as : List ℤ) (h : as.length ≤ n) :
    horner p u ((List.range n).map (fun j => as.getD j 0)) = horner p u as := by
  rw [list_getD_pad as n h,horner_append_zeros]

end HermiteIntegerEvaluator


open Section5Verified.HermiteProposal Aux_w_53_hermite
open scoped BigOperators
set_option autoImplicit false

namespace HermiteIntegerEvaluator

noncomputable def lowNormalization (k : ℕ) : ℝ :=
  (Real.sqrt (Real.sqrt (2*Real.pi)))⁻¹*(Real.sqrt (k.factorial:ℝ))⁻¹

noncomputable def realLowCoefficient (k j : ℕ) : ℝ :=
  lowNormalization k * ((Polynomial.hermite k).coeff j : ℤ) *
    (2*Real.sqrt (bulkLambda k))^j

theorem realLowCoefficient_length (q p N K k : ℕ) (γ : ℝ) :
    ((constants q p N K γ).lowCoefficients k).length = k+1 := by
  simp [constants, Polynomial.natDegree_hermite]

theorem realLowCoefficient_encoded (q p N K k j : ℕ) (γ : ℝ) (hj : j < k+1) :
    ((constants q p N K γ).lowCoefficients k).getD j 0 =
      encode p (realLowCoefficient k j) := by
  have H (f : Fin (k+1) → ℤ) : (List.ofFn f).getD j 0 = f ⟨j,hj⟩ := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hj]
    rfl
  simp only [constants, Polynomial.natDegree_hermite]
  rw [H]
  rfl

theorem realLowCoefficient_outside (q p N K k j : ℕ) (γ : ℝ) (hj : k+1 ≤ j) :
    ((constants q p N K γ).lowCoefficients k).getD j 0 = 0 := by
  have H : ((constants q p N K γ).lowCoefficients k).length ≤ j := by
    rwa [realLowCoefficient_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none H]
  rfl

theorem low_hermite_wave_formula (k : ℕ) (u : ℝ) :
    section5_hermite_wave k (2*Real.sqrt (bulkLambda k)*u) =
      (∑ j ∈ Finset.range (k+1), realLowCoefficient k j * u^j) *
        Real.exp (-(bulkLambda k*u^2)) := by
  let d := Real.sqrt (bulkLambda k)
  let x := 2*d*u
  have hp : 0 ≤ bulkLambda k := by unfold bulkLambda; positivity
  have he : -(x^2/2) = 2*(-(bulkLambda k*u^2)) := by
    dsimp [x]
    rw [mul_pow,mul_pow,show d^2 = bulkLambda k from Real.sq_sqrt hp]
    ring
  have hExp : Real.sqrt (Real.exp (-(x^2/2))) = Real.exp (-(bulkLambda k*u^2)) := by
    rw [he, two_mul, Real.exp_add, ← pow_two, Real.sqrt_sq (Real.exp_pos _).le]
  have hGaussian : Real.sqrt (phi x) =
      (Real.sqrt (Real.sqrt (2*Real.pi)))⁻¹ * Real.exp (-(bulkLambda k*u^2)) := by
    rw [phi_def,Real.sqrt_mul (by positivity),Real.sqrt_inv,hExp]
  have hPoly : Hpoly k x = ∑ j ∈ Finset.range (k+1),
      ((Polynomial.hermite k).coeff j:ℤ)*(2*d)^j*u^j := by
    unfold Hpoly
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,Polynomial.natDegree_hermite]
    apply Finset.sum_congr rfl
    intro j hj
    change ((Polynomial.hermite k).coeff j:ℝ)*x^j = _
    rw [show x^j = (2*d)^j*u^j from mul_pow _ _ _]
    ring
  change section5_hermite_wave k x = _
  rw [section5_hermite_wave,hGaussian,h1D,hPoly]
  have H : (∑ j ∈ Finset.range (k+1), realLowCoefficient k j * u^j) =
      lowNormalization k * (∑ j ∈ Finset.range (k+1),
        ((Polynomial.hermite k).coeff j:ℤ)*(2*d)^j*u^j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold realLowCoefficient d
    ring
  rw [H]
  unfold lowNormalization
  ring

end HermiteIntegerEvaluator


open QAlgorithms

set_option autoImplicit false
set_option linter.all false

namespace HermiteIntegerEvaluator

theorem selected_degree_polynomial (p q n K k : ℕ) (γ : ℝ) (u : ℤ)
    (hk : k < K) (cs : List ℤ)
    (hcs : cs = (List.range (K+1)).map
      (fun j => ((constants q p n K γ).lowCoefficients k).getD j 0)) :
    horner p u cs = horner p u ((constants q p n K γ).lowCoefficients k) := by
  rw [hcs]
  apply horner_tag_coefficients
  rw [realLowCoefficient_length]
  omega

theorem signed_trig_selects_parity (C : Constants) (p k : ℕ) (θ : ℤ) :
    let v := phaseReduce θ C.period/4
    let x := square p v
    let odd : ℤ := if k%2=1 then -1 else 0
    let polarity : ℤ := if (k/2)%2=1 then -1 else 0
    let g := if odd < 0 then multiply p v (horner p x C.sinCoefficients)
      else horner p x C.cosCoefficients
    (if polarity < 0 then -g else g) = signedTrig p C k θ := by
  intro v x odd polarity g
  have E (a : ℕ) : (if a%2=1 then (-1:ℤ) else 0) < 0 ↔ ¬a%2=0 := by
    have H := Nat.mod_lt a (by decide : 0 < 2)
    by_cases h : a%2=1
    · simp [h]
    · have h' : a%2=0 := by omega
      simp [h']
  dsimp only [g,odd,polarity,signedTrig,v,x]
  simp only [E]
  by_cases Ho : k%2=0 <;> by_cases Hp : (k/2)%2=0 <;> simp [Ho,Hp]

theorem exact_threshold_from_selected_body (q p K k j : ℕ) (C : Constants)
    (low high : ℤ)
    (hLow : k<K → low =
      let lam := (2*(k:ℤ)+1)*(scale p/2)
      let d := squareRoot p lam
      let x := ((j:ℤ)-(2^(q-1):ℕ))*C.gridStep
      let u := clip (-C.boundU) C.boundU (ratio p x (2*d))
      multiply p (horner p u (C.lowCoefficients k))
        (horner p (-(multiply p lam (square p u))/C.lowExpScale) C.expCoefficients))
    (hHigh : ¬k<K → high =
      let lam := (2*(k:ℤ)+1)*(scale p/2)
      let d := squareRoot p lam
      let x := ((j:ℤ)-(2^(q-1):ℕ))*C.gridStep
      let u := clip (-C.boundU) C.boundU (ratio p x (2*d))
      let g := squareRoot p (scale p-square p u)
      let t := ratio p u (scale p+g)
      let θ := multiply p lam (multiply p u g+2*arctanWord p C t)
      ratio p (signedTrig p C k θ) (squareRoot p (multiply p d g))) :
    let lam := (2*(k:ℤ)+1)*(scale p/2)
    let d := squareRoot p lam
    let x := ((j:ℤ)-(2^(q-1):ℕ))*C.gridStep
    let u := clip (-C.boundU) C.boundU (ratio p x (2*d))
    let body := if (k:ℤ)-K < 0 then low else high
    let value := multiply p (C.packetScale ((q+(k+1).log2)/2+2)) (multiply p (window p u) body)
    clip 0 (scale p-1) ((scale p+value)/2) = (threshold K q p C k j:ℤ) := by
  intro lam d x u body value
  have hs : 0 ≤ scale p-1 := by have := scale_pos p; omega
  have hC := (clip_bounds 0 (scale p-1) ((scale p+raw K q p C k j)/2) hs).1
  unfold threshold
  change _ = ((clip 0 (scale p-1) ((scale p+raw K q p C k j)/2)).toNat:ℤ)
  rw [Int.toNat_of_nonneg hC]
  have E : (k:ℤ)-K < 0 ↔ k<K := by omega
  dsimp only [value,body,u,x,d,lam,raw]
  simp only [E]
  by_cases h : k<K
  · simp only [h,if_true,hLow h]
  · simp only [h,if_false,hHigh h]

end HermiteIntegerEvaluator


open Section5Verified.HermiteArithmetic
set_option autoImplicit false

namespace HermiteArithmeticTrace

theorem verifies_register_map {m : ℕ} {α : Type} (e : α → Emitter m ℕ)
    (Q : α → ℕ → LiveValues → Prop) (F : α → LiveValues → ℤ)
    (h : ∀ a, Satisfies (e a) (Q a) (F a))
    (hStable : ∀ a n n' u v, n ≤ n' → (∀ j < n, v j = u j) →
      Q a n u → Q a n' v ∧ F a v = F a u)
    (xs : List α) :
    Verifies (xs.mapM e)
      (fun n u => ∀ a ∈ xs, Q a n u)
      (fun _ u ys n' v => (∀ j ∈ ys, j < n') ∧ ys.map v = xs.map (fun a => F a u)) := by
  induction xs with
  | nil =>
    intro s u before hp hs
    change s.next ≤ s.next ∧ safe m u s.code ∧
      ((∀ j ∈ ([] : List ℕ), j < s.next) ∧ ([] : List ℕ).map before = []) ∧ _
    exact ⟨le_rfl,hs,⟨by simp,rfl⟩,fun _ _ => rfl⟩
  | cons a xs ih =>
    rw [List.mapM_cons]
    intro s initial before hp hs
    let H := h a s initial (hp a (by simp)) hs
    let T := e a s
    let mid := run initial T.2.code
    have HN : s.next ≤ T.2.next := H.1
    have ha : T.1 < T.2.next := H.2.1
    have hs' : safe m initial T.2.code := H.2.2.1
    have hVal : mid T.1 = F a before := H.2.2.2.1
    have hkeep : ∀ j < s.next, mid j = before j := H.2.2.2.2
    have stable (b : α) (hb : b ∈ xs) :
        Q b T.2.next mid ∧ F b mid = F b before :=
      hStable b s.next T.2.next before mid HN hkeep (hp b (List.mem_cons_of_mem _ hb))
    let W := (xs.mapM e) T.2
    let after := run initial W.2.code
    have J := ih T.2 initial (fun b hb => (stable b hb).1) hs'
    have hW : T.2.next ≤ W.2.next := J.1
    have hkeep' : ∀ j < T.2.next, after j = mid j := J.2.2.2
    change s.next ≤ W.2.next ∧ safe m initial W.2.code ∧
      ((∀ j ∈ T.1::W.1,j < W.2.next) ∧ (T.1::W.1).map after = (a::xs).map (fun b => F b before)) ∧ _
    refine ⟨HN.trans hW,J.2.1,⟨?_,?_⟩,fun j hj => (hkeep' j (hj.trans_le HN)).trans (hkeep j hj)⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ha.trans_le hW
      · exact J.2.2.1.1 j hj
    · rw [List.map_cons,List.map_cons,hkeep' _ ha,hVal,J.2.2.1.2]
      congr 1
      apply List.map_congr_left
      intro b hb
      exact (stable b hb).2

theorem verifies_constant_map {m : ℕ} (as : List ℤ) :
    Verifies (as.mapM (constant (m := m)))
      (fun _ _ => ∀ a ∈ as, a.natAbs < 2^m)
      (fun _ _ xs n v => (∀ j ∈ xs, j < n) ∧ xs.map v = as) := by
  have H := verifies_register_map (constant (m := m))
    (fun a _ _ => a.natAbs < 2^m) (fun a _ => a)
    (fun a => Satisfies.emit (.constant a)) (fun _ _ _ _ _ _ _ h => ⟨h,rfl⟩) as
  have E : as.map (fun x : ℤ => x) = as := by simp
  simpa only [E] using H

end HermiteArithmeticTrace


open HermiteIntegerEvaluator

set_option autoImplicit false

namespace HermiteArithmeticTrace

theorem satisfies_tag_scale {m : ℕ} (C : Constants) (q k current deg : ℕ)
    (hw : (q+(k+1).log2)/2+2 ≤ q)
    (hFit : ∀ w ≤ q, k+(widthThreshold q w).natAbs < 2^m ∧ (C.packetScale w).natAbs < 2^m) :
    Satisfies (selectScale (m := m) C q deg current (List.range (q+1)))
      (fun n u => deg < n ∧ current < n ∧ u deg = k)
      (fun _ => C.packetScale ((q+(k+1).log2)/2+2)) := by
  rw [selectScale_eq_lookup]
  apply Verifies.satisfies
  refine Verifies.consequence (Verifies.of_satisfies (satisfies_lookup deg current _)) ?_ ?_
  · intro n u h
    refine ⟨h.1,h.2.1,?_⟩
    intro kv hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    rw [h.2.2,Int.natAbs_natCast]
    exact hFit j (by have := List.mem_range.mp hj; omega)
  · intro n u addr n' v h v'
    refine ⟨v'.1,?_⟩
    rw [v'.2,h.2.2]
    exact pickScale_eq C q k (u current) hw

def selectedDegree (K k : ℕ) : ℕ := Min.min k (K-1)

theorem pickLowCoefficient_eq_high (C : Constants) (K k i : ℕ) (base : ℤ)
    (hK : 0 < K) (hk : K ≤ k) :
    pick ((List.range K).map fun j : ℕ => ((j:ℤ),(C.lowCoefficients j).getD i 0)) k base =
      (C.lowCoefficients (K-1)).getD i 0 := by
  apply pick_range_last _ (K-1) _ _ _ _ (by omega) (by exact_mod_cast (show K-1 ≤ k by omega))
  intro j hj hj'
  omega

theorem satisfies_tag_coefficient {m : ℕ} (C : Constants) (K k current deg j : ℕ)
    (hFit : ∀ i < K, k+i < 2^m ∧ ((C.lowCoefficients i).getD j 0).natAbs < 2^m) :
    Satisfies (selectLowCoefficient (m := m) C deg j current (List.range K))
      (fun n u => deg < n ∧ current < n ∧ u deg = k ∧ u current=0)
      (fun _ => if K=0 then 0 else (C.lowCoefficients (selectedDegree K k)).getD j 0) := by
  rw [selectLowCoefficient_eq_lookup]
  apply Verifies.satisfies
  refine Verifies.consequence (Verifies.of_satisfies (satisfies_lookup deg current _)) ?_ ?_
  · intro n u h
    refine ⟨h.1,h.2.1,?_⟩
    intro kv hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    rw [h.2.2.1,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hFit i (List.mem_range.mp hi)
  · intro n u addr n' v h v'
    refine ⟨v'.1,?_⟩
    rw [v'.2,h.2.2.1,h.2.2.2]
    by_cases hK : K = 0
    · simp [hK,pick]
    · rw [if_neg hK]
      by_cases hk : k < K
      · rw [pickLowCoefficient_eq _ _ _ _ _ hk]
        simp only [selectedDegree,min_eq_left (show k ≤ K-1 by omega)]
      · rw [pickLowCoefficient_eq_high _ _ _ _ _ (by omega) (by omega)]
        simp only [selectedDegree,min_eq_right (show K-1 ≤ k by omega)]

theorem verifies_tag_coefficient_map {m : ℕ} (C : Constants) (K k current deg : ℕ)
    (hFit : ∀ j ≤ K, ∀ i < K, k+i < 2^m ∧
      ((C.lowCoefficients i).getD j 0).natAbs < 2^m) :
    Verifies ((List.range (K+1)).mapM
        (fun j => selectLowCoefficient (m := m) C deg j current (List.range K)))
      (fun n u => deg < n ∧ current < n ∧ u deg = k ∧ u current=0)
      (fun _ _ ys n' v => (∀ j ∈ ys, j < n') ∧
        ys.map v = (List.range (K+1)).map (fun j =>
          if K=0 then 0 else (C.lowCoefficients (selectedDegree K k)).getD j 0)) := by
  let Q : ℕ → LiveValues → Prop := fun n u => deg < n ∧ current < n ∧ u deg = k ∧ u current=0
  let G (j : ℕ) := if K=0 then 0 else (C.lowCoefficients (selectedDegree K k)).getD j 0
  let op (j : ℕ) : Emitter m ℕ := selectLowCoefficient C deg j current (List.range K)
  have hs (j : ℕ) : Satisfies (op j) (fun n u => j ≤ K ∧ Q n u) (fun _ => G j) := by
    by_cases hj : j ≤ K
    · exact (satisfies_tag_coefficient C K k current deg j (hFit j hj)).weaken
        (fun _ _ h => h.2)
    · intro s u before h hs
      exact False.elim (hj h.1)
  have stable (j n n' : ℕ) (u v : LiveValues) (h : n ≤ n')
      (hv : ∀ i < n, v i = u i) (H : j ≤ K ∧ Q n u) :
      (j ≤ K ∧ Q n' v) ∧ G j = G j :=
    ⟨⟨H.1,H.2.1.trans_le h,H.2.2.1.trans_le h,(hv deg H.2.1).trans H.2.2.2.1,
      (hv current H.2.2.1).trans H.2.2.2.2⟩,rfl⟩
  apply (verifies_register_map op (fun j n u => j ≤ K ∧ Q n u) (fun j _ => G j)
    hs stable (List.range (K+1))).consequence
  · intro n u h j hj
    exact ⟨by have := List.mem_range.mp hj; omega,h⟩
  · intro n u xs n' v _ H
    exact H

end HermiteArithmeticTrace


open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal
open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace HermiteArithmeticTrace

attribute [local irreducible] profileCoordinates profileWindow profileLow profilePhase profileHigh profileThreshold

def ProfileTag (q K k : ℕ) (z : Qubits q) (C : Constants) (i : Inputs) (n : ℕ) (u : LiveValues) : Prop :=
  i.offset < n ∧ i.twiceLambda < n ∧ i.packetScale < n ∧ i.isLow < n ∧ i.isOdd < n ∧ i.isNegative < n ∧
  u i.offset = (bitsValue z:ℤ)-(2^(q-1):ℕ) ∧ u i.twiceLambda = 2*(k:ℤ)+1 ∧
  u i.packetScale = C.packetScale ((q+(k+1).log2)/2+2) ∧ u i.isLow = (k:ℤ)-K ∧
  u i.isOdd = (if k%2=1 then -1 else 0) ∧
  u i.isNegative = (if (k/2)%2=1 then -1 else 0) ∧
  (∀ j ∈ i.lowCoefficients, j < n) ∧
  i.lowCoefficients.map u = (List.range (K+1)).map (fun j =>
    if K=0 then 0 else (C.lowCoefficients (selectedDegree K k)).getD j 0)

theorem exact_compile_profile {r q p n K k : ℕ} (hr : 3 ≤ r) (γ : ℝ) (z : Qubits q)
    (i : Inputs) (hp : 2 ≤ p) (hε : (scale p:ℝ)⁻¹ ≤ 1/100) :
    let C := constants q p n K γ
    ExactFragment (compileProfile hr p C i) (ProfileTag q K k z C i)
      (fun _ _ a next v => a < next ∧ v a = (threshold K q p C k (bitsValue z):ℤ)) := by
  intro C s initial before h
  obtain ⟨ho,hd,hs,hf,hi,hn,eOff,eD,eScale,eFlag,eOdd,eNeg,hCoeff,eCoeff⟩ := h
  let lam := (2*(k:ℤ)+1)*(scale p/2)
  let d := squareRoot p lam
  let x := ((bitsValue z:ℤ)-(2^(q-1):ℕ))*C.gridStep
  let u := HermiteIntegerEvaluator.clip (-C.boundU) C.boundU (ratio p x (2*d))
  let G := squareRoot p (scale p-square p u)
  have hDomain := simple_profile_word_domains p q n K k γ (ratio p x (2*d)) hp hε
  have hBound : 0 ≤ C.boundU := hDomain.1
  let S := profileCoordinates hr p C i s
  let vS := run initial S.2.code
  let sa := S.1.1
  let zero := S.1.2.1
  let two := S.1.2.2.1
  let four := S.1.2.2.2.1
  let la := S.1.2.2.2.2.1
  let dd := S.1.2.2.2.2.2.1
  let X := S.1.2.2.2.2.2.2.1
  let X₂ := S.1.2.2.2.2.2.2.2
  have HS := exact_coordinates hr C i hBound ((by decide : 1 ≤ 2).trans hp) s initial ⟨ho,hd,by
    change 0 ≤ before i.twiceLambda
    rw [eD]
    positivity⟩
  have HS' : sa < S.2.next ∧ zero < S.2.next ∧ two < S.2.next ∧ four < S.2.next ∧
      la < S.2.next ∧ dd < S.2.next ∧ X < S.2.next ∧ X₂ < S.2.next ∧
      vS sa = scale p ∧ vS zero = 0 ∧ vS two = 2 ∧ vS four = 4 ∧ vS la = lam ∧
      vS dd = d ∧ vS X = u ∧ vS X₂ = square p u := by
    have H := HS.2.1
    change sa < S.2.next ∧ zero < S.2.next ∧ two < S.2.next ∧ four < S.2.next ∧
      la < S.2.next ∧ dd < S.2.next ∧ X < S.2.next ∧ X₂ < S.2.next ∧
      vS sa = scale p ∧ vS zero = 0 ∧ vS two = 2 ∧ vS four = 4 ∧
      vS la = before i.twiceLambda*(scale p/2) ∧
      vS dd = squareRoot p (before i.twiceLambda*(scale p/2)) ∧
      vS X = HermiteIntegerEvaluator.clip (-C.boundU) C.boundU
        (ratio p (before i.offset*C.gridStep) (2*squareRoot p (before i.twiceLambda*(scale p/2)))) ∧
      vS X₂ = square p (HermiteIntegerEvaluator.clip (-C.boundU) C.boundU
        (ratio p (before i.offset*C.gridStep) (2*squareRoot p (before i.twiceLambda*(scale p/2))))) at H
    simpa only [eOff,eD,lam,d,x,u] using H
  obtain ⟨lSa,lZ,lTwo,lFour,lLa,lD,lX,lX₂,aSa,aZ,aTwo,aFour,aLa,aD,aX,aX₂⟩ := HS'
  let W := profileWindow sa zero X₂ S.2
  let vW := run initial W.2.code
  have HW := exact_window (m := r*2) (p := p) S.2 initial ⟨lSa,lZ,lX₂,aSa,aZ,u,aX₂⟩
  have keepW (j : ℕ) (hj : j < S.2.next) : vW j = vS j := HW.2.2 j hj
  let L := profileLow sa zero la X X₂ C i W.2
  let vL := run initial L.2.code
  have lW := HS.1.trans HW.1
  have HL := exact_profile_low (m := r*2) (p := p) C i
    (by change 0 < K+1; omega) W.2 initial
    ⟨lSa.trans_le HW.1,lZ.trans_le HW.1,lLa.trans_le HW.1,lX.trans_le HW.1,lX₂.trans_le HW.1,
      hf.trans_le lW,(keepW sa lSa).trans aSa,(keepW zero lZ).trans aZ,
      fun j hj => (hCoeff j hj).trans_le lW⟩
  have keepL (j : ℕ) (hj : j < S.2.next) : vL j = vS j :=
    (HL.2.2 j (hj.trans_le HW.1)).trans (keepW j hj)
  have lL := HW.1.trans HL.1
  let P := profilePhase hr sa two X X₂ la C L.2
  let vP := run initial P.2.code
  have aSquare : vL X₂ = square p (vL X) := by
    rw [keepL X₂ lX₂,keepL X lX,aX₂,aX]
  have aRad : 0 ≤ scale p-square p (vL X) := by
    rw [keepL X lX,aX]
    exact hDomain.2.2.1
  have HP := exact_profile_phase (p := p) hr sa two X X₂ la C L.2 initial
    ⟨lSa.trans_le lL,lTwo.trans_le lL,lX.trans_le lL,lX₂.trans_le lL,lLa.trans_le lL,
      (keepL sa lSa).trans aSa,(keepL two lTwo).trans aTwo,aSquare,aRad⟩
  have lP := lL.trans HP.1
  have keepP (j : ℕ) (hj : j < S.2.next) : vP j = vS j :=
    (HP.2.2 j (hj.trans_le lL)).trans (keepL j hj)
  let g := P.1.1
  let θ := P.1.2
  let phase := multiply p lam (multiply p u G + 2*arctanWord p C (ratio p u (scale p+G)))
  have aG : vP g = G := by
    have H : vP g = squareRoot p (scale p-square p (vL X)) := HP.2.1.2.2.1
    simpa only [G,keepL X lX,aX] using H
  have aθ : vP θ = phase := by
    have H : vP θ = multiply p (vL la) (multiply p (vL X) (squareRoot p (scale p-square p (vL X)))+
      2*arctanWord p C (ratio p (vL X) (scale p+squareRoot p (scale p-square p (vL X))))) := HP.2.1.2.2.2
    simpa only [phase,G,keepL X lX,keepL la lLa,aX,aLa] using H
  let H := profileHigh hr sa two four θ dd g C i P.2
  let vH := run initial H.2.code
  have aRad' : 0 ≤ multiply p (vP dd) (vP g) := by
    rw [keepP dd lD,aD,aG]
    exact hDomain.2.2.2.1
  have aDen : 0 < squareRoot p (multiply p (vP dd) (vP g)) := by
    rw [keepP dd lD,aD,aG]
    exact hDomain.2.2.2.2
  have HH := exact_profile_high (p := p) hr sa two four θ dd g C i hDomain.2.1 P.2 initial
    ⟨lSa.trans_le lP,lTwo.trans_le lP,lFour.trans_le lP,HP.2.1.2.1,lD.trans_le lP,HP.2.1.1,
      hi.trans_le (HS.1.trans lP),hn.trans_le (HS.1.trans lP),
      (keepP sa lSa).trans aSa,(keepP two lTwo).trans aTwo,(keepP four lFour).trans aFour,aRad',aDen⟩
  have lH := lP.trans HH.1
  have keepH (j : ℕ) (hj : j < S.2.next) : vH j = vS j :=
    (HH.2.2 j (hj.trans_le lP)).trans (keepP j hj)
  have hW : vH W.1 = window p u :=
    (HH.2.2 _ (HW.2.1.1.trans_le (HL.1.trans HP.1))).trans
      ((HP.2.2 _ (HW.2.1.1.trans_le HL.1)).trans
        ((HL.2.2 _ HW.2.1.1).trans (HW.2.1.2 u aX₂)))
  let T := profileThreshold sa zero two L.1 H.1 W.1 i H.2
  have HT := exact_profile_threshold (m := r*2) (p := p) i H.2 initial
    ⟨lSa.trans_le lH,lZ.trans_le lH,lTwo.trans_le lH,HL.2.1.1.trans_le (HP.1.trans HH.1),
      HH.2.1.1,HW.2.1.1.trans_le (HL.1.trans (HP.1.trans HH.1)),hf.trans_le (HS.1.trans lH),
      hs.trans_le (HS.1.trans lH),(keepH sa lSa).trans aSa,(keepH zero lZ).trans aZ,(keepH two lTwo).trans aTwo⟩
  change s.next ≤ T.2.next ∧ (T.1 < T.2.next ∧ run initial T.2.code T.1 = _) ∧ _
  refine ⟨HS.1.trans (lH.trans HT.1),⟨HT.2.1.1,?_⟩,?_⟩
  · have hLow (hk : k<K) : vH L.1 = multiply p (horner p u (C.lowCoefficients k))
        (horner p (-multiply p lam (square p u)/C.lowExpScale) C.expCoefficients) := by
      have E := (HH.2.2 L.1 (HL.2.1.1.trans_le HP.1)).trans (HP.2.2 L.1 HL.2.1.1)
      have V : vL L.1 = multiply p (horner p (vW X) (i.lowCoefficients.map vW))
          (horner p (-multiply p (if vW i.isLow < 0 then vW la else 0) (vW X₂)/C.lowExpScale) C.expCoefficients) :=
        HL.2.1.2
      have aFlag : vW i.isLow < 0 := by
        have HSf : vS i.isLow = before i.isLow := HS.2.2 _ hf
        rw [keepW _ (hf.trans_le HS.1),HSf,eFlag]
        omega
      have aCs : i.lowCoefficients.map vW = (List.range (K+1)).map
          (fun j => (C.lowCoefficients k).getD j 0) := by
        rw [show i.lowCoefficients.map vW = i.lowCoefficients.map before from
          List.map_congr_left (fun j hj => (keepW j ((hCoeff j hj).trans_le HS.1)).trans (HS.2.2 j (hCoeff j hj))),eCoeff]
        simp only [if_neg (show K ≠ 0 by omega),selectedDegree,min_eq_left (show k ≤ K-1 by omega)]
      calc
        _ = vL L.1 := E
        _ = _ := by
          rw [V,if_pos aFlag,keepW X lX,aX,keepW X₂ lX₂,aX₂,keepW la lLa,aLa]
          rw [selected_degree_polynomial p q n K k γ u hk _ aCs]
    have hHigh : vH H.1 = ratio p (signedTrig p C k phase) (squareRoot p (multiply p d G)) := by
      let arg := phaseReduce (vP θ) C.period/4
      let f := if vP i.isOdd < 0 then multiply p arg (horner p (square p arg) C.sinCoefficients)
        else horner p (square p arg) C.cosCoefficients
      have V : vH H.1 = ratio p (if vP i.isNegative < 0 then -f else f)
          (squareRoot p (multiply p (vP dd) (vP g))) := HH.2.1.2
      have O : vP i.isOdd = (if k%2=1 then -1 else 0) :=
        (keepP _ (hi.trans_le HS.1)).trans ((HS.2.2 _ hi).trans eOdd)
      have N : vP i.isNegative = (if (k/2)%2=1 then -1 else 0) :=
        (keepP _ (hn.trans_le HS.1)).trans ((HS.2.2 _ hn).trans eNeg)
      rw [V,keepP dd lD,aD,aG]
      congr 1
      simp only [f,arg,O,N,aθ]
      exact signed_trig_selects_parity C p k phase
    have V : run initial T.2.code T.1 = HermiteIntegerEvaluator.clip 0 (scale p-1)
        ((scale p + multiply p (vH i.packetScale)
          (multiply p (vH W.1) (if vH i.isLow < 0 then vH L.1 else vH H.1)))/2) := HT.2.1.2
    have aFlag : vH i.isLow = (k:ℤ)-K := (keepH _ (hf.trans_le HS.1)).trans ((HS.2.2 _ hf).trans eFlag)
    have aPacket : vH i.packetScale = C.packetScale ((q+(k+1).log2)/2+2) :=
      (keepH _ (hs.trans_le HS.1)).trans ((HS.2.2 _ hs).trans eScale)
    rw [V,aFlag,aPacket,hW]
    exact exact_threshold_from_selected_body q p K k (bitsValue z) C _ _ hLow (fun _ => hHigh)
  · intro j hj
    exact (HT.2.2 j (hj.trans_le (HS.1.trans lH))).trans
      ((keepH j (hj.trans_le HS.1)).trans (HS.2.2 j hj))

end HermiteArithmeticTrace


open HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

namespace HermiteArithmeticTrace

theorem appends_select_scale {m : ℕ} (C : Constants) (q k current : ℕ) (xs : List ℕ) :
    Appends (selectScale (m := m) C q k current xs) := by
  induction xs generalizing current with
  | nil => exact Appends.pure current
  | cons w ws ih =>
    simp only [selectScale]
    repeat first
    | exact appends_constant _
    | exact appends_sub _ _
    | exact appends_select _ _ _
    | apply Appends.bind
    | intro x
    | apply ih

theorem appends_select_coefficient {m : ℕ} (C : Constants) (k j current : ℕ) (xs : List ℕ) :
    Appends (selectLowCoefficient (m := m) C k j current xs) := by
  induction xs generalizing current with
  | nil => exact Appends.pure current
  | cons w ws ih =>
    simp only [selectLowCoefficient]
    repeat first
    | exact appends_constant _
    | exact appends_sub _ _
    | exact appends_select _ _ _
    | apply Appends.bind
    | intro x
    | apply ih

theorem appends_compile_tag {m : ℕ} (K q k j odd negative : ℕ) (C : Constants) :
    Appends (compileTag (m := m) K q k j odd negative C) := by
  simp only [compileTag]
  repeat first
  | exact appends_constant _
  | exact appends_sub _ _
  | exact appends_multiplyConst _ _
  | exact appends_add _ _
  | exact appends_select_scale _ _ _ _ _
  | exact Appends.mapM _ (fun j => appends_select_coefficient C k j _ _) _
  | exact Appends.pure _
  | apply Appends.bind
  | intro x

theorem fresh_select_scale {m : ℕ} (C : Constants) (q k current : ℕ) (xs : List ℕ) :
    Fresh (selectScale (m := m) C q k current xs) := by
  induction xs generalizing current with
  | nil => exact Fresh.pure current
  | cons w ws ih =>
    simp only [selectScale]
    repeat first
    | exact fresh_constant _
    | exact fresh_sub _ _
    | exact fresh_select _ _ _
    | apply Fresh.bind
    | intro x
    | apply ih

theorem fresh_select_coefficient {m : ℕ} (C : Constants) (k j current : ℕ) (xs : List ℕ) :
    Fresh (selectLowCoefficient (m := m) C k j current xs) := by
  induction xs generalizing current with
  | nil => exact Fresh.pure current
  | cons w ws ih =>
    simp only [selectLowCoefficient]
    repeat first
    | exact fresh_constant _
    | exact fresh_sub _ _
    | exact fresh_select _ _ _
    | apply Fresh.bind
    | intro x
    | apply ih

theorem fresh_compile_tag {m : ℕ} (K q k j odd negative : ℕ) (C : Constants) :
    Fresh (compileTag (m := m) K q k j odd negative C) := by
  simp only [compileTag]
  repeat first
  | exact fresh_constant _
  | exact fresh_sub _ _
  | exact fresh_multiplyConst _ _
  | exact fresh_add _ _
  | exact fresh_select_scale _ _ _ _ _
  | exact Fresh.mapM _ (fun j => fresh_select_coefficient C k j _ _) _
  | exact Fresh.pure _
  | apply Fresh.bind
  | intro x

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic

set_option autoImplicit false

namespace HermiteArithmeticTrace

theorem satisfies_mul_const {m : ℕ} (a : ℕ) (b : ℤ) :
    Satisfies (multiplyConst (m := m) a b)
      (fun n u => a < n ∧ b.natAbs < 2^m ∧ b.natAbs*(u a).natAbs < 2^m)
      (fun u => b*u a) := by
  refine Satisfies.bind (Satisfies.emit (.constant b)) (fun i => Satisfies.emit (.mul i a)) ?_ ?_
  · intro n u h
    exact h.2.1
  · intro n u v i n' h hn hi hOut hKeep
    change v i = b at hOut
    change ((v i).natAbs*(v a).natAbs < 2^m) ∧ v i*v a = _
    rw [hOut,hKeep a h.1]
    exact ⟨h.2.2,rfl⟩

theorem satisfies_add_const {m : ℕ} (a : ℕ) (b : ℤ) :
    Satisfies (constant b >>= fun i => add (m := m) a i)
      (fun n u => a < n ∧ (u a).natAbs+b.natAbs < 2^m)
      (fun u => u a+b) := by
  refine Satisfies.bind (Satisfies.emit (.constant b)) (fun i => Satisfies.emit (.add a i)) ?_ ?_
  · intro n u h
    change b.natAbs < 2^m
    omega
  · intro n u v i n' h hn hi hOut hKeep
    change v i = b at hOut
    change ((v a).natAbs+(v i).natAbs < 2^m) ∧ v a+v i = _
    rw [hOut,hKeep a h.1]
    exact ⟨h.2,rfl⟩

theorem satisfies_twice_lambda {m : ℕ} (a : ℕ) :
    Satisfies (multiplyConst (m := m) a 2 >>= fun t => constant 1 >>= add t)
      (fun n u => a < n ∧ 2 < 2^m ∧ 2*(u a).natAbs+1 < 2^m)
      (fun u => 2*u a+1) := by
  refine Satisfies.bind (satisfies_mul_const a 2) (fun t => satisfies_add_const t 1) ?_ ?_
  · intro n u h
    change a < n ∧ 2 < 2^m ∧ 2*(u a).natAbs < 2^m
    omega
  · intro n u v i n' h hn hi hOut hKeep
    change v i = 2*u a at hOut
    change (i < n' ∧ (v i).natAbs+1 < 2^m) ∧ v i+1 = _
    rw [hOut,Int.natAbs_mul]
    exact ⟨⟨hi,h.2.2⟩,rfl⟩

structure ScalarTag where
  zero : ℕ
  offset : ℕ
  twiceLambda : ℕ
  isLow : ℕ

def emitScalarTag {m : ℕ} (K q k j : ℕ) : Emitter m ScalarTag := do
  let zero ← constant 0
  let offset ← constant (2^(q-1)) >>= sub j
  let twiceLambda ← multiplyConst k 2 >>= fun t => constant 1 >>= add t
  let isLow ← constant K >>= sub k
  pure ⟨zero,offset,twiceLambda,isLow⟩

theorem scalarTag_compiler_eq {m : ℕ} (K q k j odd negative : ℕ) (C : HermiteIntegerEvaluator.Constants) :
    compileTag (m := m) K q k j odd negative C = (do
      let S ← emitScalarTag K q k j
      let packetScale ← selectScale C q k S.zero (List.range (q+1))
      let lowCoefficients ← (List.range (K+1)).mapM
        (fun i => selectLowCoefficient C k i S.zero (List.range K))
      pure ⟨S.offset,S.twiceLambda,packetScale,S.isLow,odd,negative,lowCoefficients⟩) := by
  simp only [compileTag,emitScalarTag,bind_assoc,pure_bind]

theorem verifies_scalar_tag {m : ℕ} (K q k j : ℕ) :
    Verifies (emitScalarTag (m := m) K q k j)
      (fun n u => k < n ∧ j < n ∧ 2 < 2^m ∧
        (u j).natAbs+(2^(q-1):ℤ).natAbs < 2^m ∧
        2*(u k).natAbs+1 < 2^m ∧ (u k).natAbs+K < 2^m)
      (fun _ u s n' v => s.zero < n' ∧ s.offset < n' ∧ s.twiceLambda < n' ∧ s.isLow < n' ∧
        v s.zero = 0 ∧ v s.offset = u j-2^(q-1) ∧ v s.twiceLambda = 2*u k+1 ∧ v s.isLow = u k-K) := by
  intro s initial before hp hs
  obtain ⟨hk,hj,h2,hJ,hK,hL⟩ := hp
  let T0 := constant (m := m) 0 s
  let u0 := run initial T0.2.code
  have E0 := (Satisfies.emit (m := m) (.constant 0)) s initial (by
    change 0 < 2^m
    omega) hs
  have k0 : u0 k = before k := E0.2.2.2.2 k hk
  have j0 : u0 j = before j := E0.2.2.2.2 j hj
  let T1 := (constant (2^(q-1)) >>= sub j) T0.2
  let u1 := run initial T1.2.code
  have E1 := satisfies_sub_const (m := m) j (2^(q-1)) T0.2 initial
    ⟨hj.trans_le E0.1,by change (u0 j).natAbs+_ < _; rwa [j0]⟩ E0.2.2.1
  have k1 : u1 k = before k := (E1.2.2.2.2 k (hk.trans_le E0.1)).trans k0
  let T2 := (multiplyConst k 2 >>= fun t => constant 1 >>= add t) T1.2
  let u2 := run initial T2.2.code
  have E2 := satisfies_twice_lambda (m := m) k T1.2 initial
    ⟨hk.trans_le (E0.1.trans E1.1),h2,by change 2*(u1 k).natAbs+1 < _; rwa [k1]⟩ E1.2.2.1
  have k2 : u2 k = before k := (E2.2.2.2.2 k (hk.trans_le (E0.1.trans E1.1))).trans k1
  let T3 := (constant K >>= sub k) T2.2
  let u3 := run initial T3.2.code
  have E3 := satisfies_sub_const (m := m) k K T2.2 initial
    ⟨hk.trans_le (E0.1.trans (E1.1.trans E2.1)),by change (u2 k).natAbs+(K:ℤ).natAbs < _; rwa [k2,Int.natAbs_natCast]⟩ E2.2.2.1
  have h0 : T0.1 < T0.2.next := E0.2.1
  have h1 : T1.1 < T1.2.next := E1.2.1
  have h2' : T2.1 < T2.2.next := E2.2.1
  have h3 : T3.1 < T3.2.next := E3.2.1
  have L0 := E0.1
  have L1 := E1.1
  have L2 := E2.1
  have L3 := E3.1
  change s.next ≤ T3.2.next ∧ safe m initial T3.2.code ∧
    (T0.1 < T3.2.next ∧ T1.1 < T3.2.next ∧ T2.1 < T3.2.next ∧ T3.1 < T3.2.next ∧
     u3 T0.1 = 0 ∧ u3 T1.1 = before j-2^(q-1) ∧ u3 T2.1 = 2*before k+1 ∧ u3 T3.1 = before k-K) ∧ _
  refine ⟨L0.trans (L1.trans (L2.trans L3)), E3.2.2.1,
    ⟨h0.trans_le (L1.trans (L2.trans L3)),h1.trans_le (L2.trans L3), h2'.trans_le L3,h3,?_,?_,?_,?_⟩,?_⟩
  · exact (E3.2.2.2.2 _ (h0.trans_le (L1.trans L2))).trans
      ((E2.2.2.2.2 _ (h0.trans_le L1)).trans ((E1.2.2.2.2 _ h0).trans E0.2.2.2.1))
  · exact (E3.2.2.2.2 _ (h1.trans_le L2)).trans
      ((E2.2.2.2.2 _ h1).trans (E1.2.2.2.1.trans (congrArg (fun x => x-2^(q-1)) j0)))
  · exact (E3.2.2.2.2 _ h2').trans (E2.2.2.2.1.trans (congrArg (fun x => 2*x+1) k1))
  · exact E3.2.2.2.1.trans (congrArg (fun x : ℤ => x-(K:ℤ)) k2)
  · intro j hj
    exact (E3.2.2.2.2 _ (hj.trans_le (L0.trans (L1.trans L2)))).trans
      ((E2.2.2.2.2 _ (hj.trans_le (L0.trans L1))).trans
        ((E1.2.2.2.2 _ (hj.trans_le L0)).trans (E0.2.2.2.2 _ hj)))

end HermiteArithmeticTrace


open HermiteIntegerEvaluator Section5Verified.HermiteArithmetic

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace HermiteArithmeticTrace

theorem verifies_tag {m : ℕ} (C : Constants) (K q k deg sample odd negative : ℕ)
    (hw : (q+(k+1).log2)/2+2 ≤ q)
    (hScale : ∀ w ≤ q, k+(widthThreshold q w).natAbs < 2^m ∧ (C.packetScale w).natAbs < 2^m)
    (hCoeff : ∀ j ≤ K, ∀ i < K, k+i < 2^m ∧ ((C.lowCoefficients i).getD j 0).natAbs < 2^m) :
    Verifies (compileTag (m := m) K q deg sample odd negative C)
      (fun n u => deg < n ∧ sample < n ∧ odd < n ∧ negative < n ∧ u deg = k ∧ 2 < 2^m ∧
        (u sample).natAbs+(2^(q-1):ℤ).natAbs < 2^m ∧ 2*k+1 < 2^m ∧ k+K < 2^m)
      (fun _ u s n' v =>
        s.offset < n' ∧ s.twiceLambda < n' ∧ s.packetScale < n' ∧ s.isLow < n' ∧
        s.isOdd = odd ∧ s.isNegative = negative ∧ odd < n' ∧ negative < n' ∧
        v s.offset = u sample-2^(q-1) ∧ v s.twiceLambda = 2*(k:ℤ)+1 ∧
        v s.packetScale = C.packetScale ((q+(k+1).log2)/2+2) ∧ v s.isLow = (k:ℤ)-K ∧
        v odd = u odd ∧ v negative = u negative ∧
        (∀ i ∈ s.lowCoefficients, i < n') ∧
        s.lowCoefficients.map v = (List.range (K+1)).map (fun j =>
          if K=0 then 0 else (C.lowCoefficients (selectedDegree K k)).getD j 0)) := by
  rw [scalarTag_compiler_eq]
  intro s initial before hp hs
  obtain ⟨hd,hj,ho,hn,hK,hTwo,hSample,hk,hkK⟩ := hp
  change run initial s.code deg = (k:ℤ) at hK
  let T0 := emitScalarTag (m := m) K q deg sample s
  let u0 := run initial T0.2.code
  let a := T0.1
  have E0 := verifies_scalar_tag (m := m) K q deg sample s initial
     ⟨hd,hj,hTwo,hSample,by simpa only [hK,Int.natAbs_natCast] using hk,
       by simpa only [hK,Int.natAbs_natCast] using hkK⟩ hs
  obtain ⟨h0,h1,h2,h3,v0,v1,v2,v3⟩ := E0.2.2.1
  have L0 := E0.1
  have hK0 : u0 deg = k := (E0.2.2.2 deg hd).trans hK
  let T1 := selectScale C q deg a.zero (List.range (q+1)) T0.2
  let u1 := run initial T1.2.code
  have E1 := satisfies_tag_scale (m := m) C q k a.zero deg hw hScale T0.2 initial
    ⟨hd.trans_le L0,h0,hK0⟩ E0.2.1
  have L1 := E1.1
  have hT1 : T1.1 < T1.2.next := E1.2.1
  have hV1 : u1 T1.1 = C.packetScale ((q+(k+1).log2)/2+2) := E1.2.2.2.1
  have hK1 : u1 deg = k := (E1.2.2.2.2 deg (hd.trans_le L0)).trans hK0
  have hZero1 : u1 a.zero = 0 := (E1.2.2.2.2 _ h0).trans v0
  let T2 := ((List.range (K+1)).mapM
    (fun j => selectLowCoefficient C deg j a.zero (List.range K))) T1.2
  let u2 := run initial T2.2.code
  have E2 := verifies_tag_coefficient_map (m := m) C K k a.zero deg hCoeff T1.2 initial
    ⟨hd.trans_le (L0.trans L1),h0.trans_le L1,hK1,hZero1⟩ E1.2.2.1
  have L2 := E2.1
  have keep0 (j : ℕ) (hj : j < T0.2.next) : u2 j = u0 j :=
    (E2.2.2.2 j (hj.trans_le L1)).trans (E1.2.2.2.2 j hj)
  have keep (j : ℕ) (hj : j < s.next) : u2 j = before j :=
    (keep0 j (hj.trans_le L0)).trans (E0.2.2.2 j hj)
  refine ⟨L0.trans (L1.trans L2),E2.2.1,?_,keep⟩
  refine ⟨h1.trans_le (L1.trans L2),h2.trans_le (L1.trans L2),hT1.trans_le L2,
    h3.trans_le (L1.trans L2),rfl,rfl,ho.trans_le (L0.trans (L1.trans L2)),
    hn.trans_le (L0.trans (L1.trans L2)),(keep0 _ h1).trans v1,
    (keep0 _ h2).trans (v2.trans (by rw [hK])),(E2.2.2.2 _ hT1).trans hV1,
    (keep0 _ h3).trans (v3.trans (by rw [hK])),keep _ ho,keep _ hn,E2.2.2.1.1,E2.2.2.1.2⟩

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false
set_option linter.all false

namespace HermiteArithmeticTrace

theorem exact_tag {m : ℕ} (C : Constants) (K q k deg sample odd negative : ℕ)
    (hw : (q+(k+1).log2)/2+2 ≤ q) :
    ExactFragment (compileTag (m := m) K q deg sample odd negative C)
      (fun n u => deg < n ∧ sample < n ∧ odd < n ∧ negative < n ∧ u deg = k)
      (fun _ u s n' v =>
        s.offset < n' ∧ s.twiceLambda < n' ∧ s.packetScale < n' ∧ s.isLow < n' ∧
        s.isOdd = odd ∧ s.isNegative = negative ∧ odd < n' ∧ negative < n' ∧
        v s.offset = u sample-2^(q-1) ∧ v s.twiceLambda = 2*(k:ℤ)+1 ∧
        v s.packetScale = C.packetScale ((q+(k+1).log2)/2+2) ∧ v s.isLow = (k:ℤ)-K ∧
        v odd = u odd ∧ v negative = u negative ∧
        (∀ i ∈ s.lowCoefficients, i < n') ∧
        s.lowCoefficients.map v = (List.range (K+1)).map (fun j =>
          if K=0 then 0 else (C.lowCoefficients (selectedDegree K k)).getD j 0)) := by
  apply ExactFragment.fragment (appends_compile_tag K q deg sample odd negative C)
    (fresh_compile_tag K q deg sample odd negative C)
  intro start u h T
  let L : Finset ℕ := Finset.range (q+1)
  let A : Finset (ℕ × ℕ) := Finset.range (K+1) ×ˢ Finset.range K
  let Lb := L.sup (fun w => k+(widthThreshold q w).natAbs+(C.packetScale w).natAbs)
  let Ab := A.sup (fun ji => k+ji.2+((C.lowCoefficients ji.2).getD ji.1 0).natAbs)
  let w := 3+2*k+1+k+K+(u sample).natAbs+(2^(q-1):ℤ).natAbs+Lb+Ab
  have H : w < 2^w := Nat.lt_two_pow_self
  have hL (i : ℕ) (hi : i ≤ q) :
      k+(widthThreshold q i).natAbs < 2^w ∧ (C.packetScale i).natAbs < 2^w := by
    have B : k+(widthThreshold q i).natAbs+(C.packetScale i).natAbs ≤ Lb :=
      Finset.le_sup (f := fun i => k+(widthThreshold q i).natAbs+(C.packetScale i).natAbs)
        (b := i) (Finset.mem_range.mpr (by omega))
    dsimp only [w] at H ⊢
    omega
  have hA (j : ℕ) (hj : j ≤ K) (i : ℕ) (hi : i < K) :
      k+i < 2^w ∧ ((C.lowCoefficients i).getD j 0).natAbs < 2^w := by
    have B : k+i+((C.lowCoefficients i).getD j 0).natAbs ≤ Ab :=
      Finset.le_sup (f := fun ji : ℕ × ℕ => k+ji.2+((C.lowCoefficients ji.2).getD ji.1 0).natAbs)
        (b := (j,i)) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr hi⟩)
    dsimp only [w] at H ⊢
    omega
  obtain ⟨hk,hj,ho,hn,hK⟩ := h
  let s : Build w := ⟨start,[]⟩
  have G := verifies_tag (m := w) C K q k deg sample odd negative hw hL hA s u
    ⟨hk,hj,ho,hn,hK,by dsimp only [w] at H ⊢; omega,by
        change (u sample).natAbs+(2^(q-1):ℤ).natAbs < 2^w
        dsimp only [w] at H ⊢
        omega,
      by dsimp only [w] at H ⊢; omega,by dsimp only [w] at H ⊢; omega⟩ trivial
  have E := same_compileTag (m := w) (m' := m) K q deg sample odd negative C s
  change T = ((compileTag K q deg sample odd negative C s).1,
    (compileTag K q deg sample odd negative C s).2.retag m) at E
  rw [E]
  exact G.2.2.1

end HermiteArithmeticTrace


open Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

set_option autoImplicit false

namespace HermiteArithmeticTrace

def compareRegisters {m : ℕ} (a b : ℕ) : Emitter m ℕ :=
  sub a b >>= fun test => constant 0 >>= fun z => constant 1 >>= chooseBySign test z

private theorem load_indicator_one {m : ℕ} (test z : ℕ) :
    Satisfies (constant 1 >>= chooseBySign (m := m) test z)
      (fun n u => test < n ∧ z < n ∧ 1 < 2^m)
      (fun u => if u test < 0 then u z else 1) := by
  refine Satisfies.bind (Satisfies.emit (.constant 1)) (fun o => Satisfies.emit (.select test z o)) ?_ ?_
  · intro n u h
    exact h.2.2
  · intro n u v o n' h hn ho hOut hKeep
    change v o = 1 at hOut
    change True ∧ (if v test < 0 then v z else v o) = _
    rw [hOut,hKeep test h.1,hKeep z h.2.1]
    exact ⟨trivial,rfl⟩

private theorem load_indicator {m : ℕ} (test : ℕ) :
    Satisfies (constant 0 >>= fun z => constant 1 >>= chooseBySign (m := m) test z)
      (fun n _ => test < n ∧ 1 < 2^m)
      (fun u => if u test < 0 then 0 else 1) := by
  refine Satisfies.bind (Satisfies.emit (.constant 0)) (load_indicator_one test) ?_ ?_
  · intro n u h
    change 0 < 2^m
    omega
  · intro n u v z n' h hn hz hOut hKeep
    change v z = 0 at hOut
    rw [hOut,hKeep test h.1]
    exact ⟨⟨h.1.trans_le hn,hz,h.2⟩,rfl⟩

theorem satisfies_comparator {m : ℕ} (a b : ℕ) :
    Satisfies (compareRegisters (m := m) a b)
      (fun n u => a < n ∧ 1 < 2^m ∧ (u a).natAbs+(u b).natAbs < 2^m)
      (fun u => if u b ≤ u a then 1 else 0) := by
  unfold compareRegisters
  refine Satisfies.bind (satisfies_sub a b) load_indicator ?_ ?_
  · intro n u h
    exact ⟨h.1,h.2.2⟩
  · intro n u v test n' h hn ht hOut hKeep
    refine ⟨⟨ht,h.2.1⟩,?_⟩
    rw [hOut]
    by_cases J : u b ≤ u a
    · simp [J,show ¬u a-u b<0 from by omega]
    · simp [J,show u a-u b<0 from by omega]

theorem threshold_integer_value (K q p : ℕ) (C : Constants) (k j : ℕ) :
    (threshold K q p C k j:ℤ) =
      HermiteIntegerEvaluator.clip 0 (scale p-1) ((scale p+raw K q p C k j)/2) := by
  unfold threshold
  have H := scale_pos p
  exact Int.toNat_of_nonneg (le_max_left _ _)

end HermiteArithmeticTrace


open QAlgorithms QuantumLTF.Example HermiteIntegerEvaluator Section5Verified.HermiteArithmetic

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace HermiteArithmeticTrace

attribute [local irreducible] compileTag compileProfile

private theorem step_at_HermiteExactPortableOutput (u : LiveValues) (op : Operation) (reg : ℕ) :
    (Instruction.mk op reg).step u reg = op.eval u := Function.update_self ..

private theorem step_other_HermiteExactPortableOutput (u : LiveValues) (op : Operation) (dst reg : ℕ) (h : reg ≠ dst) :
    (Instruction.mk op dst).step u reg = u reg := Function.update_of_ne h _ _

theorem comparator_raw_run {m start a b : ℕ} (u : LiveValues) (ha : a < start) (hb : b < start) :
    let T := compareRegisters (m := m) a b ⟨start,[]⟩
    run u T.2.code T.1 = if u b ≤ u a then 1 else 0 := by
  intro T
  dsimp only [T,compareRegisters,constant,sub,neg,add,chooseBySign,emit,Bind.bind,StateT.bind,run]
  simp only [List.nil_append,List.cons_append,List.foldl_cons,List.foldl_nil]
  simp (disch := first | decide | omega) only [Nat.add_assoc,Nat.reduceAdd,step_at_HermiteExactPortableOutput,step_other_HermiteExactPortableOutput,Operation.eval]
  by_cases h : u b ≤ u a
  · have H : ¬u a + -u b < 0 := by omega
    simp [h,H]
  · have H : u a + -u b < 0 := by omega
    simp [h,H]

theorem exact_compare_registers {m a b : ℕ} :
    ExactFragment (compareRegisters (m := m) a b)
      (fun n _ => a < n ∧ b < n)
      (fun _ u out n v => out < n ∧ v out = if u b ≤ u a then 1 else 0) := by
  refine ExactFragment.fragment ?_ ?_ ?_
  · exact Appends.bind (appends_sub a b) (fun d =>
      Appends.bind (appends_constant 0) (fun z =>
      Appends.bind (appends_constant 1) (fun o => appends_select d z o)))
  · exact Fresh.bind (fresh_sub a b) (fun d =>
      Fresh.bind (fresh_constant 0) (fun z =>
      Fresh.bind (fresh_constant 1) (fun o => fresh_select d z o)))
  · intro n u h T
    refine ⟨?_,comparator_raw_run u h.1 h.2⟩
    change n+4 < n+5
    omega

private theorem trace_degree_width (q k : ℕ) (hq : 4 ≤ q) (hk : k+1 ≤ 2^(q-4)) :
    (q+(k+1).log2)/2+2 ≤ q := by
  have H := Nat.pow_log_le_self 2 (show k+1 ≠ 0 by omega)
  rw [← Nat.log2_eq_log_two] at H
  have H' := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (H.trans hk)
  omega

theorem portable_trace_exact_output (K q p n r : ℕ) (hr : 3 ≤ r) (γ : ℝ)
    (hq : 4 ≤ q) (hp : 2 ≤ p) (hε : (scale p:ℝ)⁻¹ ≤ 1/100)
    (k : ℕ) (z : Qubits q) (coins : Qubits p) (hk : k+1 ≤ 2^(q-4)) :
    let C := constants q p n K γ
    let T := trace r K q p hr C
    let u := initial k z coins
    run u T.2.code T.1 = if threshold K q p C k (bitsValue z) ≤ bitsValue coins then 1 else 0 := by
  intro C T u
  let s : Build (r*2) := ⟨5,[]⟩
  let A := compileTag K q 0 1 2 3 C s
  let vA := run u A.2.code
  have E := exact_tag (m := r*2) C K q k 0 1 2 3 (trace_degree_width q k hq hk) s u
    ⟨by change 0<5; decide,by change 1<5; decide,by change 2<5; decide,by change 3<5; decide,rfl⟩
  have lA : 5 ≤ A.2.next := E.1
  obtain ⟨hO,hL,hP,hF,hOdd,hNeg,lOdd,lNeg,eO,eL,eP,eF,eOdd,eNeg,hCoeff,eCoeff⟩ := E.2.1
  have hTag : ProfileTag q K k z C A.1 A.2.next vA := by
    refine ⟨hO,hL,hP,hF,?_,?_,?_,eL,eP,eF,?_,?_,hCoeff,eCoeff⟩
    · rw [hOdd]
      exact lOdd
    · rw [hNeg]
      exact lNeg
    · have hPow : ((2^(q-1):ℕ):ℤ) = 2^(q-1) := by push_cast; rfl
      rw [hPow]
      exact eO
    · rw [hOdd]
      exact eOdd
    · rw [hNeg]
      exact eNeg
  let P := compileProfile hr p C A.1 A.2
  let vP := run u P.2.code
  have EP := exact_compile_profile (p := p) (n := n) (K := K) (k := k) hr γ z A.1 (by omega) hε A.2 u hTag
  have hCoin : vP 4 = (bitsValue coins:ℤ) :=
    (EP.2.2 4 ((show 4 < 5 by decide).trans_le lA)).trans (E.2.2 4 (by change 4 < 5; decide))
  let R := compareRegisters 4 P.1 P.2
  have RC := exact_compare_registers (m := r*2) (a := 4) (b := P.1) P.2 u
    ⟨(show 4 < 5 by decide).trans_le (lA.trans EP.1),EP.2.1.1⟩
  have HC : run u R.2.code R.1 = (if vP P.1 ≤ vP 4 then 1 else 0) := RC.2.1.2
  have HP : vP P.1 = (threshold K q p C k (bitsValue z):ℤ) := EP.2.1.2
  change run u R.2.code R.1 = _
  rw [HC,HP,hCoin]
  simp only [Int.ofNat_le]

end HermiteArithmeticTrace

open QAlgorithms QuantumLTF.Example HermiteIntegerEvaluator Section5Verified.HermiteArithmetic HermiteArithmeticTrace

theorem solution :
  ∀ (K : ℕ) (γ : ℝ), 0 < γ →
    ∀ q p n r : ℕ, ∀ (hr : 3 ≤ r),
      4 ≤ q → 8 ≤ n → 2 ≤ p → (scale p:ℝ)⁻¹ ≤ 1/100 →
      ∀ k (z : Qubits q) (coins : Qubits p), k+1 ≤ 2^(q-4) →
        let C := constants q p n K γ
        let T := trace r K q p hr C
        let u := initial k z coins
        run u T.2.code T.1 =
          if threshold K q p C k (bitsValue z) ≤ bitsValue coins then 1 else 0  := by
  intro K γ hγ q p n r hr hq hn hp hε k z coins hk
  exact portable_trace_exact_output K q p n r hr γ hq hp hε k z coins hk
