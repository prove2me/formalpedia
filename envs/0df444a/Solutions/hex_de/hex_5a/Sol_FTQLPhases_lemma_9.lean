-- Prove2me | solution 1 for FTQLPhases.lemma_9
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T22:43:47.131484+00:00
-- url     : https://prove2.me/submissions/0d1136ce-79da-4bab-baf7-9bad0003bac1

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer

open Matrix FTQLPhases

namespace D9

lemma omega_two : omega 2 = -1 := by
  unfold omega
  have : (2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ)) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

lemma omega_pow (n : ℕ) : omega 2 ^ n = omega 2 ^ (n % 2) := by
  rw [omega_two]
  conv_lhs => rw [← Nat.mod_add_div n 2, pow_add, pow_mul]
  simp

lemma omega_val_add (k l : ZMod 2) : omega 2 ^ (k + l).val = omega 2 ^ k.val * omega 2 ^ l.val := by
  rw [← pow_add, omega_pow, omega_pow (k.val + l.val), ZMod.val_add, Nat.mod_mod]

lemma omega_conj (n : ℕ) : (starRingEnd ℂ) (omega 2 ^ n) = omega 2 ^ n := by
  rw [omega_two, map_pow, map_neg, map_one]

variable {V : Type} [Fintype V] [DecidableEq V]

lemma pauliOp_apply (w : PauliVec V 2) (x y : Cfg V 2) :
    pauliOp w x y = ∏ q, if x q = y q + (w q).1 then omega 2 ^ ((w q).2 * y q).val else 0 := rfl

lemma pauliOp_zero : pauliOp (0 : PauliVec V 2) = 1 := by
  ext x y
  rw [pauliOp_apply, Matrix.one_apply]
  simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero, zero_mul, ZMod.val_zero,
    pow_zero]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, x q ≠ y q := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- Product rule for Pauli operators (qubits). -/
lemma pauliOp_mul (a b : PauliVec V 2) :
    pauliOp a * pauliOp b = (∏ q, omega 2 ^ ((a q).2 * (b q).1).val) • pauliOp (a + b) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (y + fun q => (b q).1)]
  · rw [pauliOp_apply, pauliOp_apply, pauliOp_apply, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, if_true]
    by_cases h : x q = y q + ((a q).1 + (b q).1)
    · rw [if_pos (by rw [h]; ring), if_pos h]
      rw [mul_add, omega_val_add, add_mul, omega_val_add]
      ring
    · rw [if_neg (by intro h'; apply h; rw [h']; ring), if_neg h]
      ring
  · intro z _ hz
    obtain ⟨q, hq⟩ : ∃ q, z q ≠ y q + (b q).1 := by
      by_contra hc; push_neg at hc
      exact hz (funext fun q => by rw [hc q]; rfl)
    rw [pauliOp_apply b z y, Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sum_zmod2 (f : ZMod 2 → ℂ) : ∑ t, f t = f 0 + f 1 := Fin.sum_univ_two f

lemma pauliOp_star (w : PauliVec V 2) (y x : Cfg V 2) :
    star (pauliOp w y x) = pauliOp w y x := by
  rw [pauliOp_apply]
  simp only [star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  split_ifs
  · exact omega_conj _
  · simp

lemma trace_pauli (w v : PauliVec V 2) :
    ((pauliOp w)ᴴ * pauliOp v).trace = if w = v then (2 : ℂ) ^ Fintype.card V else 0 := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, pauliOp_star]
  have inner : ∀ x : Cfg V 2, ∑ y, pauliOp w y x * pauliOp v y x =
      ∏ q, (if (w q).1 = (v q).1 then
        omega 2 ^ ((w q).2 * x q).val * omega 2 ^ ((v q).2 * x q).val else 0) := by
    intro x
    rw [Finset.sum_eq_single (x + fun q => (w q).1)]
    · rw [pauliOp_apply, pauliOp_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, if_true]
      by_cases h : (w q).1 = (v q).1
      · rw [if_pos (by rw [h]), if_pos h]
      · rw [if_neg (by intro h'; exact h (add_left_cancel h')), if_neg h, mul_zero]
    · intro y _ hy
      obtain ⟨q, hq⟩ : ∃ q, y q ≠ x q + (w q).1 := by
        by_contra hc; push_neg at hc
        exact hy (funext fun q => by rw [hc q]; rfl)
      rw [pauliOp_apply w y x, Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq]), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [inner]
  rw [← Fintype.prod_sum (fun q (t : ZMod 2) => if (w q).1 = (v q).1 then
    omega 2 ^ ((w q).2 * t).val * omega 2 ^ ((v q).2 * t).val else 0)]
  have hq : ∀ q, (∑ t : ZMod 2, if (w q).1 = (v q).1 then
      omega 2 ^ ((w q).2 * t).val * omega 2 ^ ((v q).2 * t).val else 0) =
        if w q = v q then 2 else 0 := by
    intro q
    rw [sum_zmod2]
    by_cases h1 : (w q).1 = (v q).1
    · simp only [if_pos h1, mul_zero, ZMod.val_zero, pow_zero, mul_one]
      rw [← omega_val_add]
      by_cases h2 : (w q).2 = (v q).2
      · rw [if_pos (Prod.ext h1 h2), h2]
        have : (v q).2 + (v q).2 = 0 := by
          rcases (v q).2 with ⟨k, hk⟩
          interval_cases k <;> rfl
        rw [this]; norm_num
      · rw [if_neg (fun h => h2 (congrArg Prod.snd h))]
        have : (w q).2 + (v q).2 = 1 := by
          rcases hw : (w q).2 with ⟨k, hk⟩
          rcases hv : (v q).2 with ⟨l, hl⟩
          rw [hw, hv] at h2
          interval_cases k <;> interval_cases l <;> first | rfl | exact absurd rfl h2
        rw [this, omega_two, show ZMod.val (1 : ZMod 2) = 1 from rfl]; norm_num
    · rw [if_neg (fun h => h1 (congrArg Prod.fst h))]
      simp [h1]
  simp_rw [hq]
  by_cases hwv : w = v
  · subst hwv; simp
  · rw [if_neg hwv]
    obtain ⟨q, hq'⟩ : ∃ q, w q ≠ v q := by
      by_contra hc; push_neg at hc; exact hwv (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq'])

lemma pauliCoeff_pauli (v w : PauliVec V 2) :
    pauliCoeff (pauliOp v) w = if v = w then 1 else 0 := by
  unfold pauliCoeff
  rw [trace_pauli]
  have h2 : ((2 : ℕ) : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases h : w = v
  · subst h; rw [if_pos rfl, if_pos rfl]; push_cast; field_simp
  · rw [if_neg h, if_neg (Ne.symm h), zero_div]

lemma pauliCoeff_add (K L : Op V 2) (w : PauliVec V 2) :
    pauliCoeff (K + L) w = pauliCoeff K w + pauliCoeff L w := by
  unfold pauliCoeff
  rw [Matrix.mul_add, Matrix.trace_add, add_div]

lemma pauliCoeff_sub (K L : Op V 2) (w : PauliVec V 2) :
    pauliCoeff (K - L) w = pauliCoeff K w - pauliCoeff L w := by
  unfold pauliCoeff
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_div]

lemma pauliCoeff_smul (c : ℂ) (K : Op V 2) (w : PauliVec V 2) :
    pauliCoeff (c • K) w = c * pauliCoeff K w := by
  unfold pauliCoeff
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

lemma pauliCoeff_zero (w : PauliVec V 2) : pauliCoeff (0 : Op V 2) w = 0 := by
  unfold pauliCoeff; simp

lemma pauliOp_mul_of (a b : PauliVec V 2) (h : ∀ q, (a q).2 * (b q).1 = 0) :
    pauliOp a * pauliOp b = pauliOp (a + b) := by
  rw [pauliOp_mul]
  have : (∏ q, omega 2 ^ ((a q).2 * (b q).1).val) = 1 := by
    refine Finset.prod_eq_one fun q _ => ?_
    rw [h q, ZMod.val_zero, pow_zero]
  rw [this, one_smul]

lemma pauliOp_herm (w : PauliVec V 2) (h : ∀ q, (w q).1 * (w q).2 = 0) :
    (pauliOp w)ᴴ = pauliOp w := by
  ext x y
  rw [Matrix.conjTranspose_apply, pauliOp_star, pauliOp_apply, pauliOp_apply]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h1 : y q = x q + (w q).1
  · have h2 : x q = y q + (w q).1 := by
      rw [h1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [if_pos h1, if_pos h2, h1, mul_add, omega_val_add, mul_comm (w q).2 (w q).1, h q,
      ZMod.val_zero, pow_zero, mul_one]
  · have h2 : ¬ x q = y q + (w q).1 := by
      intro h2; apply h1; rw [h2, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [if_neg h1, if_neg h2]

lemma pv_add_self (v : PauliVec V 2) : v + v = 0 := by
  funext q
  ext <;> simp [CharTwo.add_self_eq_zero]

lemma pauliOp_sq (v : PauliVec V 2) (h : ∀ q, (v q).2 * (v q).1 = 0) :
    pauliOp v * pauliOp v = 1 := by
  rw [pauliOp_mul_of v v h, pv_add_self, pauliOp_zero]

/-! ### The concrete counterexample: the 3-qubit bit-flip code. -/

def ev (i : Fin 3) : Fin 3 → ZMod 2 := fun q => if q = i then 1 else 0
def x1 : PauliVec (Fin 3) 2 := xVec (ev 0)
def x2 : PauliVec (Fin 3) 2 := xVec (ev 1)
def x3 : PauliVec (Fin 3) 2 := xVec (ev 2)
def g0 : PauliVec (Fin 3) 2 := zVec ![1, 1, 0]
def g1 : PauliVec (Fin 3) 2 := zVec ![0, 1, 1]
def sv : PauliVec (Fin 3) 2 := zVec ![1, 0, 1]

abbrev code : StabCode (Fin 3) 2 := ⟨2, fun _ => 0, ![g0, g1]⟩

def corrF : Syn 2 2 → PauliVec (Fin 3) 2 := fun σ =>
  if σ = ![1, 0] then x1 else if σ = ![1, 1] then x2 else if σ = ![0, 1] then x3 else 0

lemma synd_apply (w : PauliVec (Fin 3) 2) :
    code.synd id w = ![(w 0).1 + (w 1).1, (w 1).1 + (w 2).1] := by
  funext i
  fin_cases i <;>
    simp [StabCode.synd, symp, code, g0, g1, zVec, Fin.sum_univ_three]

lemma vec2_ext (a b : Syn 2 2) (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext i; fin_cases i
  · exact h0
  · exact h1

lemma synd_add (w w' : PauliVec (Fin 3) 2) :
    code.synd id (w + w') = code.synd id w + code.synd id w' := by
  rw [synd_apply, synd_apply, synd_apply]
  refine vec2_ext _ _ ?_ ?_ <;> simp <;> ring

lemma synd_x1 : code.synd id x1 = ![1, 0] := by
  rw [synd_apply]; refine vec2_ext _ _ ?_ ?_ <;> simp [x1, xVec, ev]
lemma synd_x2 : code.synd id x2 = ![1, 1] := by
  rw [synd_apply]; refine vec2_ext _ _ ?_ ?_ <;> simp [x2, xVec, ev]
lemma synd_x3 : code.synd id x3 = ![0, 1] := by
  rw [synd_apply]; refine vec2_ext _ _ ?_ ?_ <;> simp [x3, xVec, ev]
lemma synd_sv : code.synd id sv = 0 := by
  rw [synd_apply]; refine vec2_ext _ _ ?_ ?_ <;> simp [sv, zVec]
lemma synd_zero : code.synd id (0 : PauliVec (Fin 3) 2) = 0 := by
  rw [synd_apply]; refine vec2_ext _ _ ?_ ?_ <;> simp

lemma syn_cases (σ : Syn 2 2) :
    σ = ![0, 0] ∨ σ = ![1, 0] ∨ σ = ![1, 1] ∨ σ = ![0, 1] := by
  have h0 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by
    rcases a with ⟨k, hk⟩; interval_cases k
    · left; rfl
    · right; rfl
  rcases h0 (σ 0) with ha | ha <;> rcases h0 (σ 1) with hb | hb
  · left; exact vec2_ext _ _ (by simp [ha]) (by simp [hb])
  · right; right; right; exact vec2_ext _ _ (by simp [ha]) (by simp [hb])
  · right; left; exact vec2_ext _ _ (by simp [ha]) (by simp [hb])
  · right; right; left; exact vec2_ext _ _ (by simp [ha]) (by simp [hb])

lemma corr_x1 : corrF ![1, 0] = x1 := by simp [corrF]
lemma corr_x2 : corrF ![1, 1] = x2 := by
  unfold corrF
  rw [if_neg (by intro h; have := congrFun h 1; simp at this), if_pos rfl]
lemma corr_x3 : corrF ![0, 1] = x3 := by
  unfold corrF
  rw [if_neg (by intro h; have := congrFun h 0; simp at this),
    if_neg (by intro h; have := congrFun h 0; simp at this), if_pos rfl]
lemma corr_zero : corrF ![0, 0] = 0 := by
  unfold corrF
  rw [if_neg (by intro h; have := congrFun h 0; simp at this),
    if_neg (by intro h; have := congrFun h 0; simp at this),
    if_neg (by intro h; have := congrFun h 1; simp at this)]

lemma zero_syn : (0 : Syn 2 2) = ![0, 0] := vec2_ext _ _ rfl rfl

lemma synd_corr (σ : Syn 2 2) : code.synd id (corrF σ) = σ := by
  rcases syn_cases σ with rfl | rfl | rfl | rfl
  · rw [corr_zero, synd_zero, zero_syn]
  · rw [corr_x1, synd_x1]
  · rw [corr_x2, synd_x2]
  · rw [corr_x3, synd_x3]

lemma neg_syn (σ : Syn 2 2) : -σ = σ := by
  funext i
  exact ZMod.neg_eq_self_mod_two _

lemma neg_pv (v : PauliVec (Fin 3) 2) : -v = v := by
  rw [neg_eq_iff_add_eq_zero, pv_add_self]

lemma hcorr_holds (w : PauliVec (Fin 3) 2) :
    code.synd id (corrF (code.synd id w)) = -code.synd id w ∧
      corrF (-code.synd id w) = -corrF (code.synd id w) := by
  refine ⟨?_, ?_⟩
  · rw [synd_corr, neg_syn]
  · rw [neg_syn, neg_pv]

/-! Stabilizer facts. -/

lemma genOp_eq (i : Fin code.m) : code.genOp i = pauliOp (code.gen i) := by
  simp [StabCode.genOp, code]

lemma ztype_mul (b b' : Fin 3 → ZMod 2) :
    pauliOp (zVec b : PauliVec (Fin 3) 2) * pauliOp (zVec b') = pauliOp (zVec (b + b')) := by
  rw [pauliOp_mul_of _ _ (fun q => by simp [zVec])]
  congr 1

lemma code_stab : code.IsStabilizer := by
  refine ⟨fun i j => ?_, fun a ha => ?_⟩
  · rw [genOp_eq, genOp_eq]
    have hz : ∀ k : Fin code.m, ∃ b, code.gen k = zVec b := by
      intro k; fin_cases k
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hz i
    obtain ⟨b', hb'⟩ := hz j
    rw [hb, hb', ztype_mul, ztype_mul, add_comm]
  · let T : Submonoid (Op (Fin 3) 2) :=
      { carrier := {A | ∃ b : Fin 3 → ZMod 2, A = pauliOp (zVec b)}
        mul_mem' := by
          rintro _ _ ⟨b, rfl⟩ ⟨b', rfl⟩
          exact ⟨b + b', ztype_mul b b'⟩
        one_mem' := ⟨0, by
          rw [show (zVec (0 : Fin 3 → ZMod 2) : PauliVec (Fin 3) 2) = 0 by
            funext q; simp [zVec], pauliOp_zero]⟩ }
    have hle : Submonoid.closure (Set.range code.genOp) ≤ T := by
      rw [Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      rw [genOp_eq]
      fin_cases i
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    intro hmem
    obtain ⟨b, hb⟩ := hle hmem
    have ha1 : a = 1 := by
      rcases a with ⟨k, hk⟩; interval_cases k
      · exact absurd rfl ha
      · rfl
    subst ha1
    have h00 := congrFun (congrFun hb 0) 0
    rw [pauliOp_apply] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    rw [omega_two] at h00
    simp [zVec] at h00
    rw [show ZMod.val (1 : ZMod 2) = 1 from rfl] at h00
    norm_num at h00

lemma sv_eq : sv = g0 + g1 := by
  funext q; fin_cases q <;> simp [sv, g0, g1, zVec] <;> rfl

lemma sv_mem : sv ∈ code.stabSpan := by
  rw [sv_eq]
  exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨0, rfl⟩)
    (AddSubgroup.subset_closure ⟨1, rfl⟩)

def Zsub : AddSubgroup (PauliVec (Fin 3) 2) where
  carrier := {w | ∀ q, (w q).1 = 0}
  add_mem' := by
    intro a b ha hb q
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp [ha q, hb q]
  zero_mem' := by intro q; simp
  neg_mem' := by
    intro a ha q
    simp only [Set.mem_setOf_eq] at ha ⊢
    simp [ha q]

lemma stab_le_Z : code.stabSpan ≤ Zsub := by
  unfold StabCode.stabSpan
  rw [AddSubgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · intro q; simp [code, g0, zVec]
  · intro q; simp [code, g1, zVec]

lemma fail_vec_not_mem : x3 + (x1 + x2) ∉ code.stabSpan := by
  intro h
  have := stab_le_Z h 0
  simp [x1, x2, x3, xVec, ev] at this

/-- The six correctable Pauli vectors. -/
lemma correctable (w : PauliVec (Fin 3) 2)
    (hw : w = 0 ∨ w = sv ∨ w = x1 ∨ w = x1 + sv ∨ w = x2 ∨ w = x2 + sv) :
    corrF (code.synd id w) + w ∈ code.stabSpan := by
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [synd_zero, zero_syn, corr_zero, add_zero]; exact AddSubgroup.zero_mem _
  · rw [synd_sv, zero_syn, corr_zero, zero_add]; exact sv_mem
  · rw [synd_x1, corr_x1, pv_add_self]; exact AddSubgroup.zero_mem _
  · rw [synd_add, synd_x1, synd_sv, add_zero, corr_x1, ← add_assoc, pv_add_self, zero_add]
    exact sv_mem
  · rw [synd_x2, corr_x2, pv_add_self]; exact AddSubgroup.zero_mem _
  · rw [synd_add, synd_x2, synd_sv, add_zero, corr_x2, ← add_assoc, pv_add_self, zero_add]
    exact sv_mem

/-! The Kraus operators. -/

noncomputable def P1 : Op (Fin 3) 2 := pauliOp x1
noncomputable def P2 : Op (Fin 3) 2 := pauliOp x2
noncomputable def Ps : Op (Fin 3) 2 := pauliOp sv

noncomputable def K1 : Op (Fin 3) 2 := (1/2 : ℂ) • (P1 * (1 - Ps))
noncomputable def K2 : Op (Fin 3) 2 := (1/2 : ℂ) • (1 + Ps)
noncomputable def J1 : Op (Fin 3) 2 := (1/2 : ℂ) • (P2 * (1 + Ps))
noncomputable def J2 : Op (Fin 3) 2 := (1/2 : ℂ) • (1 - Ps)

lemma P1_sq : P1 * P1 = 1 := pauliOp_sq _ (fun q => by simp [x1, xVec])
lemma P2_sq : P2 * P2 = 1 := pauliOp_sq _ (fun q => by simp [x2, xVec])
lemma Ps_sq : Ps * Ps = 1 := pauliOp_sq _ (fun q => by simp [sv, zVec])
lemma P1_herm : P1ᴴ = P1 := pauliOp_herm _ (fun q => by simp [x1, xVec])
lemma P2_herm : P2ᴴ = P2 := pauliOp_herm _ (fun q => by simp [x2, xVec])
lemma Ps_herm : Psᴴ = Ps := pauliOp_herm _ (fun q => by simp [sv, zVec])

lemma P1_Ps : P1 * Ps = pauliOp (x1 + sv) := pauliOp_mul_of _ _ (fun q => by simp [x1, xVec])
lemma P2_Ps : P2 * Ps = pauliOp (x2 + sv) := pauliOp_mul_of _ _ (fun q => by simp [x2, xVec])
lemma P1_P2 : P1 * P2 = pauliOp (x1 + x2) := pauliOp_mul_of _ _ (fun q => by simp [x1, xVec])
lemma Ps_P2 : Ps * P2 = P2 * Ps := by
  rw [P2_Ps, Ps, P2, pauliOp_mul_of _ _ (fun q => by fin_cases q <;> simp [sv, x2, zVec, xVec, ev]),
    add_comm]

lemma half_star : star (1/2 : ℂ) = 1/2 := by
  rw [star_div₀, star_one, star_ofNat]

lemma mm_sub : (1 - Ps) * (1 - Ps) = (2 : ℂ) • (1 - Ps) := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, Ps_sq, two_smul]; abel
lemma pp_add : (1 + Ps) * (1 + Ps) = (2 : ℂ) • (1 + Ps) := by
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, Ps_sq, two_smul]; abel
lemma mp_zero : (1 - Ps) * (1 + Ps) = 0 := by
  rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, Ps_sq]; abel
lemma pm_zero : (1 + Ps) * (1 - Ps) = 0 := by
  rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, Ps_sq]; abel

lemma KN_valid : K1ᴴ * K1 + K2ᴴ * K2 = 1 := by
  unfold K1 K2
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, P1_herm, Ps_herm, half_star,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e1 : (1 - Ps) * P1 * (P1 * (1 - Ps)) = (2 : ℂ) • (1 - Ps) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P1, P1_sq, Matrix.one_mul, mm_sub]
  rw [e1, pp_add, smul_smul, smul_smul, ← smul_add]
  rw [sub_add_add_cancel]
  rw [← two_smul ℂ (1 : Op (Fin 3) 2), smul_smul]
  norm_num

lemma KM_valid : J1ᴴ * J1 + J2ᴴ * J2 = 1 := by
  unfold J1 J2
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, P2_herm, Ps_herm, half_star,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e1 : (1 + Ps) * P2 * (P2 * (1 + Ps)) = (2 : ℂ) • (1 + Ps) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P2, P2_sq, Matrix.one_mul, pp_add]
  rw [e1, mm_sub, smul_smul, smul_smul, ← smul_add]
  rw [add_add_sub_cancel]
  rw [← two_smul ℂ (1 : Op (Fin 3) 2), smul_smul]
  norm_num

lemma K1J1 : K1 * J1 = 0 := by
  unfold K1 J1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have : P1 * (1 - Ps) * (P2 * (1 + Ps)) = 0 := by
    have hc : (1 - Ps) * P2 = P2 * (1 - Ps) := by
      rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Ps_P2]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Ps), hc, Matrix.mul_assoc, mp_zero,
      Matrix.mul_zero, Matrix.mul_zero]
  rw [this, smul_zero]

lemma K1J2 : K1 * J2 = K1 := by
  unfold K1 J2
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mm_sub, Matrix.mul_smul,
    smul_smul]
  norm_num

lemma K2J1 : K2 * J1 = J1 := by
  unfold K2 J1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hc : (1 + Ps) * P2 = P2 * (1 + Ps) := by
    rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Ps_P2]
  rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, pp_add, Matrix.mul_smul, smul_smul]
  norm_num

lemma K2J2 : K2 * J2 = 0 := by
  unfold K2 J2
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pm_zero, smul_zero]

/-! Pauli coefficients of the Kraus operators. -/

lemma K1_eq : K1 = (1/2 : ℂ) • (pauliOp x1 - pauliOp (x1 + sv)) := by
  unfold K1; rw [mul_sub, Matrix.mul_one, P1_Ps]; rfl
lemma K2_eq : K2 = (1/2 : ℂ) • (pauliOp 0 + pauliOp sv) := by
  unfold K2; rw [pauliOp_zero]; rfl
lemma J1_eq : J1 = (1/2 : ℂ) • (pauliOp x2 + pauliOp (x2 + sv)) := by
  unfold J1; rw [mul_add, Matrix.mul_one, P2_Ps]; rfl
lemma J2_eq : J2 = (1/2 : ℂ) • (pauliOp 0 - pauliOp sv) := by
  unfold J2; rw [pauliOp_zero]; rfl

lemma supp_K1 (w : PauliVec (Fin 3) 2) (h : pauliCoeff K1 w ≠ 0) : w = x1 ∨ w = x1 + sv := by
  by_contra hc; push_neg at hc; apply h
  rw [K1_eq, pauliCoeff_smul, pauliCoeff_sub, pauliCoeff_pauli, pauliCoeff_pauli,
    if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2)]; ring
lemma supp_K2 (w : PauliVec (Fin 3) 2) (h : pauliCoeff K2 w ≠ 0) : w = 0 ∨ w = sv := by
  by_contra hc; push_neg at hc; apply h
  rw [K2_eq, pauliCoeff_smul, pauliCoeff_add, pauliCoeff_pauli, pauliCoeff_pauli,
    if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2)]; ring
lemma supp_J1 (w : PauliVec (Fin 3) 2) (h : pauliCoeff J1 w ≠ 0) : w = x2 ∨ w = x2 + sv := by
  by_contra hc; push_neg at hc; apply h
  rw [J1_eq, pauliCoeff_smul, pauliCoeff_add, pauliCoeff_pauli, pauliCoeff_pauli,
    if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2)]; ring
lemma supp_J2 (w : PauliVec (Fin 3) 2) (h : pauliCoeff J2 w ≠ 0) : w = 0 ∨ w = sv := by
  by_contra hc; push_neg at hc; apply h
  rw [J2_eq, pauliCoeff_smul, pauliCoeff_sub, pauliCoeff_pauli, pauliCoeff_pauli,
    if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2)]; ring

lemma sv_ne_zero : sv ≠ 0 := by
  intro h
  have := congrArg Prod.snd (congrFun h 0)
  simp [sv, zVec] at this

lemma coeff_K1_x1 : pauliCoeff K1 x1 = 1/2 := by
  have hne : x1 + sv ≠ x1 := by
    intro h; apply sv_ne_zero
    have := congrArg (· - x1) h
    simpa using this
  rw [K1_eq, pauliCoeff_smul, pauliCoeff_sub, pauliCoeff_pauli, pauliCoeff_pauli, if_pos rfl,
    if_neg hne]; ring

lemma coeff_J1_x2 : pauliCoeff J1 x2 = 1/2 := by
  have hne : x2 + sv ≠ x2 := by
    intro h; apply sv_ne_zero
    have := congrArg (· - x2) h
    simpa using this
  rw [J1_eq, pauliCoeff_smul, pauliCoeff_add, pauliCoeff_pauli, pauliCoeff_pauli, if_pos rfl,
    if_neg hne]; ring

/-! The decompositions and their failure values. -/

noncomputable def NK : KDecomp (Fin 3) 2 where
  ι := Unit
  pr := fun _ => 1
  κ := fun _ => Fin 2
  K := fun _ => ![K1, K2]

noncomputable def MK : KDecomp (Fin 3) 2 where
  ι := Unit
  pr := fun _ => 1
  κ := fun _ => Fin 2
  K := fun _ => ![J1, J2]

lemma NK_valid : NK.IsValid := by
  refine ⟨fun _ => zero_le_one, ?_, fun _ => ?_⟩
  · show ∑ _i : Unit, (1 : ℝ) = 1
    simp
  · show ∑ j : Fin 2, (![K1, K2] j)ᴴ * ![K1, K2] j = 1
    rw [Fin.sum_univ_two]
    simpa using KN_valid

lemma MK_valid : MK.IsValid := by
  refine ⟨fun _ => zero_le_one, ?_, fun _ => ?_⟩
  · show ∑ _i : Unit, (1 : ℝ) = 1
    simp
  · show ∑ j : Fin 2, (![J1, J2] j)ᴴ * ![J1, J2] j = 1
    rw [Fin.sum_univ_two]
    simpa using KM_valid

lemma failInd_zero {κ : Type} (K : κ → Op (Fin 3) 2)
    (hK : ∀ j w, pauliCoeff (K j) w ≠ 0 →
      (w = 0 ∨ w = sv ∨ w = x1 ∨ w = x1 + sv ∨ w = x2 ∨ w = x2 + sv)) :
    code.failInd id corrF K = 0 := by
  unfold StabCode.failInd
  rw [if_neg]
  rintro ⟨j, w, hc, hf⟩
  exact hf (correctable w (hK j w hc))

lemma fail_NK : code.fail id corrF NK = 0 := by
  show ∑ _i : Unit, (1 : ℝ) * code.failInd id corrF ![K1, K2] = 0
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
  refine failInd_zero _ fun j w h => ?_
  fin_cases j
  · rcases supp_K1 w h with rfl | rfl <;> simp
  · rcases supp_K2 w h with rfl | rfl <;> simp

lemma fail_MK : code.fail id corrF MK = 0 := by
  show ∑ _i : Unit, (1 : ℝ) * code.failInd id corrF ![J1, J2] = 0
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
  refine failInd_zero _ fun j w h => ?_
  fin_cases j
  · rcases supp_J1 w h with rfl | rfl <;> simp
  · rcases supp_J2 w h with rfl | rfl <;> simp

lemma fail_comp : code.fail id corrF (NK.comp MK) = 0 := by
  show ∑ _i : Unit × Unit, ((1 : ℝ) * 1) * code.failInd id corrF
    (fun q : Fin 2 × Fin 2 => ![K1, K2] q.1 * ![J1, J2] q.2) = 0
  rw [Finset.sum_const, smul_eq_zero, mul_one, one_mul]
  right
  refine failInd_zero _ fun q w h => ?_
  rcases q with ⟨j, k⟩
  fin_cases j <;> fin_cases k
  · change pauliCoeff (K1 * J1) w ≠ 0 at h
    rw [K1J1, pauliCoeff_zero] at h; exact absurd rfl h
  · change pauliCoeff (K1 * J2) w ≠ 0 at h
    rw [K1J2] at h
    rcases supp_K1 w h with rfl | rfl <;> simp
  · change pauliCoeff (K2 * J1) w ≠ 0 at h
    rw [K2J1] at h
    rcases supp_J1 w h with rfl | rfl <;> simp
  · change pauliCoeff (K2 * J2) w ≠ 0 at h
    rw [K2J2, pauliCoeff_zero] at h; exact absurd rfl h

/-! The averaged (Pauli-twirled) composite fails. -/

lemma syn_sum : (![1, 0] : Syn 2 2) + ![1, 1] = ![0, 1] :=
  vec2_ext _ _ (by simp; rfl) (by simp)

lemma synDist_pos_K : 0 < code.synDist id ![K1, K2] ![1, 0] := by
  unfold StabCode.synDist
  refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun w _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  · refine Finset.sum_pos' (fun w _ => ?_) ⟨x1, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact Complex.normSq_nonneg _
      · exact le_rfl
    · rw [if_pos synd_x1]
      change 0 < Complex.normSq (pauliCoeff K1 x1)
      rw [coeff_K1_x1]
      norm_num

lemma synDist_pos_J : 0 < code.synDist id ![J1, J2] ![1, 1] := by
  unfold StabCode.synDist
  refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun w _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  · refine Finset.sum_pos' (fun w _ => ?_) ⟨x2, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact Complex.normSq_nonneg _
      · exact le_rfl
    · rw [if_pos synd_x2]
      change 0 < Complex.normSq (pauliCoeff J1 x2)
      rw [coeff_J1_x2]
      norm_num

lemma fail_bar :
    code.fail id corrF ((code.bar id corrF NK).comp (code.bar id corrF MK)) = 1 := by
  show ∑ _i : Unit × Unit, ((1 : ℝ) * 1) * code.failInd id corrF
    (fun q : Syn 2 2 × Syn 2 2 =>
      ((Real.sqrt (code.synDist id ![K1, K2] q.1) : ℂ) • (pauliOp (corrF q.1))ᴴ) *
      ((Real.sqrt (code.synDist id ![J1, J2] q.2) : ℂ) • (pauliOp (corrF q.2))ᴴ)) = 1
  rw [Finset.sum_const, mul_one, one_mul]
  have hcard : (Finset.univ : Finset (Unit × Unit)).card = 1 := rfl
  rw [hcard, one_smul]
  unfold StabCode.failInd
  rw [if_pos]
  refine ⟨(![1, 0], ![1, 1]), x1 + x2, ?_, ?_⟩
  · simp only
    rw [corr_x1, corr_x2]
    have h1 : (pauliOp x1)ᴴ = pauliOp x1 := P1_herm
    have h2 : (pauliOp x2)ᴴ = pauliOp x2 := P2_herm
    have h12 : pauliOp x1 * pauliOp x2 = pauliOp (x1 + x2) := P1_P2
    rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h12, pauliCoeff_smul,
      pauliCoeff_pauli, if_pos rfl, mul_one]
    have ha := synDist_pos_K
    have hb := synDist_pos_J
    exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr ha).ne')
      (by exact_mod_cast (Real.sqrt_pos.mpr hb).ne')
  · rw [synd_add, synd_x1, synd_x2, syn_sum, corr_x3]
    exact fail_vec_not_mem

end D9

open D9 in
/-- **Disproof of Lemma 9 (second inequality).** -/
theorem solution : ¬ (∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (Cd : StabCode V d) (hCd : Cd.IsStabilizer) (corr : Syn Cd.m d → PauliVec V d)
    (hcorr : ∀ w : PauliVec V d, Cd.synd id (corr (Cd.synd id w)) = -Cd.synd id w ∧
      corr (-Cd.synd id w) = -corr (Cd.synd id w))
    (N M : KDecomp V d) (hN : N.IsValid) (hM : M.IsValid),
    Cd.fail id corr (N.comp M) ≤ Cd.fail id corr N + Cd.fail id corr M +
        Cd.fail id corr ((Cd.bar id corr N).comp (Cd.bar id corr M)) ∧
    Cd.fail id corr ((Cd.bar id corr N).comp (Cd.bar id corr M)) ≤
        Cd.fail id corr N + Cd.fail id corr M + Cd.fail id corr (N.comp M)) := by
  intro H
  have h := (H (V := Fin 3) (d := 2) le_rfl code code_stab corrF hcorr_holds NK MK
    NK_valid MK_valid).2
  rw [fail_bar, fail_NK, fail_MK, fail_comp] at h
  norm_num at h
