-- Prove2me | solution 1 for QuantumHMMR.eq_20
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:45:25.888885+00:00
-- url     : https://prove2.me/submissions/bab9d8d2-857f-41db-98e6-35eae7ef7f12

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ee.hex_ec.Def_QAlgorithms_Defs_ProjectiveCliffords
import Definitions.hex_72.hex_d8.Def_QAlgorithms_Papers_Independent_Extend50_P45
import Definitions.hex_47.hex_49.Def_QuantumHMMR_rotZ
import Definitions.hex_16.hex_3d.Def_QuantumHMMR_stabDim

section
open QAlgorithms QAlgorithms.Stabilizer QAlgorithms.Papers.Independent.Extend50.P45 Matrix

namespace QuantumHMMR.Dev.Eq20

/-! ### embedOp is a star homomorphism -/

lemma embedOp_mul_eq {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  classical
  ext y z
  simp only [embedOp, Matrix.mul_apply, Matrix.of_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let f : Qubits k → Qubits n := fun u a =>
      if h : ∃ b, w b = a then u h.choose else y a
    have hfw : ∀ u, f u ∘ w = u := by
      intro u; funext b
      have h : ∃ b', w b' = w b := ⟨b, rfl⟩
      have : h.choose = b := w.injective h.choose_spec
      simp [f, h, this]
    have hfo : ∀ u a, a ∉ Set.range w → f u a = y a := by
      intro u a ha
      have : ¬ ∃ b, w b = a := fun h => ha h
      simp [f, this]
    have hinj : Function.Injective f := fun u v h => by
      rw [← hfw u, ← hfw v, h]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = f u a := fun a ha => (hfo u a ha).symm
      have h2 : ∀ a : Fin n, a ∉ Set.range w → f u a = z a := fun a ha => by
        rw [hfo u a ha]; exact hyz a ha
      rw [if_pos h1, if_pos h2, hfw]
    · intro x _ hx
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx
        refine Finset.mem_image.2 ⟨x ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        by_cases ha : ∃ b, w b = a
        · simp only [f, dif_pos ha, Function.comp_apply, ha.choose_spec]
        · rw [hfo _ a ha]; exact h1 a ha
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    split_ifs with h1 h2
    · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hyz
    all_goals simp

lemma embedOp_star {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp A w) = embedOp (star A) w := by
  classical
  ext y z
  simp only [embedOp, Matrix.star_apply, Matrix.of_apply]
  have : (∀ a : Fin n, a ∉ Set.range w → z a = y a) ↔ (∀ a : Fin n, a ∉ Set.range w → y a = z a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (mt this.1 h), star_zero]

lemma embedOp_unitary {k n : ℕ} {A : Matrix (Qubits k) (Qubits k) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [embedOp_star, ← embedOp_mul_eq, hA, embedOp_one]

lemma embedOp_smul {k n : ℕ} (r : ℂ) (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (r • A) w = r • embedOp A w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-! ### Pauli words -/

abbrev Lab (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

def letter (a b : ZMod 2) : Pauli :=
  if a = 0 then (if b = 0 then Pauli.I else Pauli.Z) else (if b = 0 then Pauli.X else Pauli.Y)

noncomputable def W {n : ℕ} (x : Lab n) : Matrix (Qubits n) (Qubits n) ℂ :=
  pauliOps fun i => letter (x.1 i) (x.2 i)

lemma pauliOps_apply {n : ℕ} (o : Fin n → Pauli) (y z : Qubits n) :
    pauliOps o y z = ∏ q, (o q).mat (y q) (z q) := by
  simp [pauliOps, PauliString.toMatrix]

lemma toMatrix_eq {n : ℕ} (P : PauliString n) :
    P.toMatrix = Complex.I ^ P.phase.val • pauliOps P.ops := by
  ext y z
  rw [Matrix.smul_apply, pauliOps_apply]
  simp [PauliString.toMatrix]

def bz (b : Bool) : ZMod 2 := if b then 1 else 0

def sgn (t : ZMod 2) : ℂ := if t = 0 then 1 else -1

noncomputable def k1 (a b : ZMod 2) : ℂ := if a ≠ 0 ∧ b ≠ 0 then Complex.I else 1

lemma z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma sgn_add (s t : ZMod 2) : sgn (s + t) = sgn s * sgn t := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z2 s with rfl | rfl <;> rcases z2 t with rfl | rfl <;> simp [sgn, h11]

lemma sgn_ne (t : ZMod 2) : sgn t ≠ 0 := by
  unfold sgn; split_ifs <;> norm_num

lemma k1_ne (a b : ZMod 2) : k1 a b ≠ 0 := by
  unfold k1; split_ifs
  · exact Complex.I_ne_zero
  · exact one_ne_zero

lemma letter_apply (a b : ZMod 2) (s t : Bool) :
    (letter a b).mat s t = if bz s = bz t + a then k1 a b * sgn (b * bz t) else 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl <;> cases s <;> cases t <;>
    simp [letter, bz, k1, sgn, Pauli.mat, pauliX, pauliY, pauliZ, h11]

def shift {n : ℕ} (a : Fin n → ZMod 2) (z : Qubits n) : Qubits n :=
  fun q => if a q = 0 then z q else !(z q)

lemma bz_shift {n : ℕ} (a : Fin n → ZMod 2) (z : Qubits n) (q : Fin n) :
    bz (shift a z q) = bz (z q) + a q := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z2 (a q) with h | h <;> cases hz : z q <;> simp [shift, bz, h, hz, h11]

lemma bz_inj : Function.Injective bz := by
  intro s t h
  cases s <;> cases t <;> simp [bz] at h ⊢

lemma cond_iff {n : ℕ} (a : Fin n → ZMod 2) (y z : Qubits n) :
    (∀ q, bz (y q) = bz (z q) + a q) ↔ y = shift a z := by
  constructor
  · intro h
    funext q
    apply bz_inj
    rw [bz_shift, h]
  · rintro rfl q
    rw [bz_shift]

noncomputable def kap {n : ℕ} (x : Lab n) : ℂ := ∏ q, k1 (x.1 q) (x.2 q)

noncomputable def chi {n : ℕ} (b : Fin n → ZMod 2) (z : Qubits n) : ℂ := ∏ q, sgn (b q * bz (z q))

lemma W_apply {n : ℕ} (x : Lab n) (y z : Qubits n) :
    W x y z = if y = shift x.1 z then kap x * chi x.2 z else 0 := by
  unfold W kap chi
  rw [pauliOps_apply]
  simp only [letter_apply]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_const]
  rw [Finset.prod_mul_distrib]
  exact if_congr (cond_iff x.1 y z) rfl rfl

lemma kap_ne {n : ℕ} (x : Lab n) : kap x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => k1_ne _ _

noncomputable def cc {n : ℕ} (x y : Lab n) : ℂ :=
  kap x * kap y * (∏ q, sgn (x.2 q * y.1 q)) / kap (x + y)

lemma cc_ne {n : ℕ} (x y : Lab n) : cc x y ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (kap_ne _) (kap_ne _))
    (Finset.prod_ne_zero_iff.2 fun _ _ => sgn_ne _)) (kap_ne _)

lemma W_mul {n : ℕ} (x y : Lab n) : W x * W y = cc x y • W (x + y) := by
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (shift y.1 k)]
  · rw [Matrix.smul_apply, W_apply, W_apply, W_apply, if_pos rfl]
    have hs : shift x.1 (shift y.1 k) = shift (x + y).1 k := by
      rw [← cond_iff]
      intro q
      rw [bz_shift, bz_shift, Prod.fst_add, Pi.add_apply]
      ring
    rw [hs]
    split_ifs with h
    · have hchi : chi x.2 (shift y.1 k) = chi x.2 k * ∏ q, sgn (x.2 q * y.1 q) := by
        unfold chi
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [bz_shift, mul_add, sgn_add]
      have hadd : chi (x + y).2 k = chi x.2 k * chi y.2 k := by
        unfold chi
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [Prod.snd_add, Pi.add_apply, add_mul, sgn_add]
      rw [hchi, smul_eq_mul, hadd, cc]
      field_simp [kap_ne (x + y)]
    · simp
  · intro j _ hj
    rw [W_apply y, if_neg hj, mul_zero]
  · simp

lemma W_zero {n : ℕ} : W (0 : Lab n) = 1 := by
  ext y z
  have hs : shift (0 : Lab n).1 z = z := by funext q; simp [shift]
  have hk : kap (0 : Lab n) = 1 := by simp [kap, k1]
  have hc : chi (0 : Lab n).2 z = 1 := by simp [chi, sgn]
  rw [W_apply, hs, hk, hc, Matrix.one_apply, one_mul]

lemma lab_add_self {n : ℕ} (x : Lab n) : x + x = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  ext q <;> simp [h]

lemma W_sq {n : ℕ} (x : Lab n) : W x * W x = 1 := by
  rw [W_mul, lab_add_self, W_zero]
  have : cc x x = 1 := by
    have hk : kap (x + x) = 1 := by rw [lab_add_self]; simp [kap, k1]
    unfold cc
    rw [hk, div_one]
    unfold kap
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun q _ => ?_
    rcases z2 (x.1 q) with h | h <;> rcases z2 (x.2 q) with h' | h' <;> simp [k1, sgn, h, h']
  rw [this, one_smul]

lemma pauli_herm (p : Pauli) (s t : Bool) : star (p.mat t s) = p.mat s t := by
  cases p <;> cases s <;> cases t <;> simp [Pauli.mat, pauliX, pauliY, pauliZ]

lemma pauliOps_star {n : ℕ} (o : Fin n → Pauli) : star (pauliOps o) = pauliOps o := by
  ext y z
  rw [Matrix.star_apply, pauliOps_apply, pauliOps_apply, star_prod]
  exact Finset.prod_congr rfl fun q _ => pauli_herm _ _ _

lemma W_unitary {n : ℕ} (x : Lab n) : W x ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have : star (W x) = W x := pauliOps_star _
  rw [this, W_sq]

lemma letters_surj {n : ℕ} (o : Fin n → Pauli) : ∃ x : Lab n, pauliOps o = W x := by
  have : ∀ p : Pauli, ∃ ab : ZMod 2 × ZMod 2, letter ab.1 ab.2 = p := by
    intro p
    cases p
    · exact ⟨(0, 0), rfl⟩
    · exact ⟨(1, 0), rfl⟩
    · exact ⟨(1, 1), rfl⟩
    · exact ⟨(0, 1), rfl⟩
  choose f hf using fun q => this (o q)
  refine ⟨(fun q => (f q).1, fun q => (f q).2), ?_⟩
  unfold W
  congr 1
  funext q
  exact (hf q).symm

lemma W_smul_inj {n : ℕ} (x y : Lab n) (s : ℂ) (h : W x = s • W y) : x = y := by
  have key : ∀ z : Qubits n, shift x.1 z = shift y.1 z ∧ kap x * chi x.2 z = s * (kap y * chi y.2 z) := by
    intro z
    have e := congrFun (congrFun h (shift x.1 z)) z
    rw [Matrix.smul_apply, W_apply, W_apply, if_pos rfl, smul_eq_mul] at e
    split_ifs at e with h1
    · exact ⟨h1, e⟩
    · rw [mul_zero] at e
      exact absurd e (mul_ne_zero (kap_ne _) (Finset.prod_ne_zero_iff.2 fun _ _ => sgn_ne _))
  have h1 : x.1 = y.1 := by
    funext q
    have := congrArg (fun f => bz (f q)) (key (fun _ => false)).1
    simpa [bz_shift] using this
  have h2 : x.2 = y.2 := by
    funext q
    have e0 := (key (fun _ => false)).2
    have eq := (key (Pi.single q true)).2
    have c0 : ∀ b : Fin n → ZMod 2, chi b (fun _ => false) = 1 := by
      intro b; simp [chi, bz, sgn]
    have cq : ∀ b : Fin n → ZMod 2, chi b (Pi.single q true) = sgn (b q) := by
      intro b
      unfold chi
      rw [Finset.prod_eq_single q]
      · simp [bz]
      · intro j _ hj
        simp [hj, bz, sgn]
      · simp
    rw [c0, c0, mul_one, mul_one] at e0
    rw [cq, cq, e0, mul_assoc] at eq
    have hs : s ≠ 0 := by
      rintro rfl; rw [zero_mul] at e0; exact kap_ne _ e0
    have eq' := mul_left_cancel₀ hs eq
    have eq'' := mul_left_cancel₀ (kap_ne y) eq'
    have sinj : ∀ a b : ZMod 2, sgn a = sgn b → a = b := by
      intro a b hab
      rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl <;> first | rfl | (norm_num [sgn] at hab)
    exact sinj _ _ eq''
  exact Prod.ext h1 h2

/-! ### Stabilizer labels form a subspace -/

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  simp [act, Matrix.mulVec_mulVec]

lemma act_one' {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) ψ = ψ := by
  simp [act]

lemma act_smul {ι : Type*} [Fintype ι] (r : ℂ) (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (r • A) ψ = r • act A ψ := by
  simp [act, Matrix.smul_mulVec]

lemma act_vsmul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (r : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (r • ψ) = r • act A ψ := by
  simp [act, Matrix.mulVec_smul]

lemma act_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (-ψ) = -act A ψ := by
  simp [act, Matrix.mulVec_neg]

def Fix {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) (x : Lab n) : Prop :=
  act (W x) ψ = ψ ∨ act (W x) ψ = -ψ

lemma pm_iff {E : Type*} [AddCommGroup E] [Module ℂ E] (v ψ : E) :
    (v = ψ ∨ v = -ψ) ↔ ∃ e : ℂ, e * e = 1 ∧ v = e • ψ := by
  constructor
  · rintro (h | h)
    · exact ⟨1, by norm_num, by simp [h]⟩
    · exact ⟨-1, by norm_num, by simp [h]⟩
  · rintro ⟨e, he, h⟩
    rcases mul_self_eq_one_iff.1 he with rfl | rfl
    · left; simpa using h
    · right; simpa using h

lemma fix_add {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) {x y : Lab n} (hx : Fix ψ x) (hy : Fix ψ y) :
    Fix ψ (x + y) := by
  by_cases hψ : ψ = 0
  · left; subst hψ; simp [act]
  obtain ⟨e, he, hx⟩ := (pm_iff _ _).1 hx
  obtain ⟨d, hd, hy⟩ := (pm_iff _ _).1 hy
  have h1 : act (W x * W y) ψ = (e * d) • ψ := by
    rw [act_mul, hy, act_vsmul, hx, smul_smul, mul_comm]
  have h2 : act (W y * W x) ψ = (e * d) • ψ := by
    rw [act_mul, hx, act_vsmul, hy, smul_smul]
  set v := act (W (x + y)) ψ with hv
  have hv0 : v ≠ 0 := by
    intro h0
    apply hψ
    have : act (W (x + y) * W (x + y)) ψ = ψ := by rw [W_sq, act_one']
    rw [act_mul, ← hv, h0] at this
    rw [← this]; simp [act]
  rw [W_mul, act_smul, ← hv] at h1
  rw [W_mul, act_smul, add_comm y x, ← hv] at h2
  have hcc : cc x y = cc y x := by
    have : (cc x y - cc y x) • v = 0 := by rw [sub_smul, h1, h2, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hv0
  have hsq : cc x y * cc x y = 1 := by
    have : (W x * W y) * (W y * W x) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (W y), W_sq, Matrix.one_mul, W_sq]
    rw [W_mul, W_mul, add_comm y x, ← hcc, smul_mul_smul_comm, W_sq] at this
    have e := congrFun (congrFun this (fun _ => false)) (fun _ => false)
    simpa using e
  refine (pm_iff _ _).2 ⟨cc x y * (e * d), ?_, ?_⟩
  · linear_combination (e * d) * (e * d) * hsq + d * d * he + hd
  · change v = _
    rw [mul_smul, ← h1, smul_smul, hsq, one_smul]

def L {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) : Submodule (ZMod 2) (Lab n) where
  carrier := {x | Fix ψ x}
  add_mem' hx hy := fix_add ψ hx hy
  zero_mem' := by
    left; rw [W_zero, act_one']
  smul_mem' c x hx := by
    rcases z2 c with rfl | rfl
    · rw [zero_smul]; left; rw [W_zero, act_one']
    · rwa [one_smul]

lemma stabDim_eq {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n)) :
    stabDim ψ = Module.finrank (ZMod 2) (L ψ) := by
  have : stabilizerLabels ψ = (L ψ : Set (Lab n)) := rfl
  unfold stabDim
  rw [this, Submodule.span_eq]

/-! ### Clause 1 -/

lemma act_zeroKet {n : ℕ} (A : Matrix (Qubits n) (Qubits n) ℂ) (y : Qubits n) :
    act A (zeroKet n) y = A y (fun _ => false) := by
  simp [act, zeroKet, ket, EuclideanSpace.single, Matrix.mulVec_single]

lemma zeroKet_apply {n : ℕ} (y : Qubits n) :
    zeroKet n y = if y = (fun _ => false) then 1 else 0 := by
  simp [zeroKet, ket]

lemma fix_zero_iff {n : ℕ} (x : Lab n) : Fix (zeroKet n) x ↔ x.1 = 0 := by
  constructor
  · intro h
    obtain ⟨e, he, h⟩ := (pm_iff _ _).1 h
    have := congrArg (fun v : EuclideanSpace ℂ (Qubits n) => v (shift x.1 (fun _ => false))) h
    simp only [act_zeroKet, PiLp.smul_apply, zeroKet_apply, W_apply, if_true] at this
    split_ifs at this with h0
    · funext q
      have := congrArg (fun f => bz (f q)) h0
      dsimp only at this
      rw [bz_shift] at this
      simpa [bz] using this
    · rw [smul_zero] at this
      exact absurd this (mul_ne_zero (kap_ne _) (Finset.prod_ne_zero_iff.2 fun _ _ => sgn_ne _))
  · intro h
    left
    ext y
    have hs : shift x.1 (fun _ => false) = (fun _ : Fin n => false) := by
      funext q; simp [shift, h]
    have hk : kap x = 1 := by simp [kap, k1, h]
    have hc : chi x.2 (fun _ => false) = 1 := by simp [chi, bz, sgn]
    rw [act_zeroKet, zeroKet_apply, W_apply, hs, hk, hc, one_mul]

lemma stabDim_zeroKet (n : ℕ) : stabDim (zeroKet n) = n := by
  rw [stabDim_eq]
  have e : L (zeroKet n) = LinearMap.range (LinearMap.inr (ZMod 2) (Fin n → ZMod 2) (Fin n → ZMod 2)) := by
    ext x
    change Fix (zeroKet n) x ↔ _
    rw [fix_zero_iff, LinearMap.range_inr, LinearMap.mem_ker, LinearMap.fst_apply]
  rw [e, LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_fin_fun]

/-! ### Clause 3 -/

lemma stabDim_rot {n : ℕ} (i : Fin n) (φ : ℝ) (ψ : EuclideanSpace ℂ (Qubits n))
    (w : Fin 1 ↪ Fin n) (hw : ∀ a, w a = i) :
    stabDim ψ ≤ stabDim (act (embedOp (k := 1) (rotZ φ) w) ψ) + 1 := by
  set R := embedOp (k := 1) (rotZ φ) w with hR
  set d : Bool → ℂ := fun b => if b then Complex.exp (-((φ : ℂ) * Complex.I))
    else Complex.exp ((φ : ℂ) * Complex.I) with hd
  have hdiag : R = Matrix.diagonal (fun y : Qubits n => d (y i)) := by
    ext y z
    rw [hR]
    simp only [embedOp, Matrix.of_apply, rotZ, Matrix.diagonal_apply]
    have hrange : ∀ a, a ∉ Set.range w ↔ a ≠ i := by
      intro a
      constructor
      · intro h e; exact h ⟨0, by rw [hw, e]⟩
      · rintro h ⟨b, hb⟩; exact h (by rw [← hb, hw])
    by_cases hyz : y = z
    · subst hyz
      simp [hw, hd]
    · rw [if_neg hyz]
      split_ifs with h1 h2 h3
      · exfalso
        apply hyz
        funext a
        by_cases ha : a = i
        · have := congrFun h2 0
          simpa [hw, ha] using this
        · exact h1 a ((hrange a).2 ha)
      · exfalso
        apply hyz
        funext a
        by_cases ha : a = i
        · have := congrFun h2 0
          simpa [hw, ha] using this
        · exact h1 a ((hrange a).2 ha)
      all_goals rfl
  have hcomm : ∀ x : Lab n, x.1 i = 0 → W x * R = R * W x := by
    intro x hx
    ext y z
    rw [hdiag, Matrix.mul_diagonal, Matrix.diagonal_mul, W_apply]
    split_ifs with h
    · have : y i = z i := by rw [h]; simp [shift, hx]
      rw [this, mul_comm]
    · simp
  have hfix : ∀ x : Lab n, x.1 i = 0 → Fix ψ x → Fix (act R ψ) x := by
    intro x hx h
    unfold Fix at h ⊢
    rw [← act_mul, hcomm x hx, act_mul]
    rcases h with h | h
    · left; rw [h]
    · right; rw [h, act_neg]
  rw [stabDim_eq, stabDim_eq]
  let p : L ψ →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj i ∘ₗ LinearMap.fst (ZMod 2) _ _) ∘ₗ (L ψ).subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker p
  have h2 : Module.finrank (ZMod 2) (LinearMap.range p) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range p)
    rwa [Module.finrank_self] at this
  have h3 : Module.finrank (ZMod 2) (LinearMap.ker p) ≤ Module.finrank (ZMod 2) (L (act R ψ)) := by
    let g : LinearMap.ker p →ₗ[ZMod 2] L (act R ψ) :=
      LinearMap.codRestrict (L (act R ψ)) ((L ψ).subtype ∘ₗ (LinearMap.ker p).subtype)
        (fun v => hfix _ (LinearMap.mem_ker.1 v.2) v.1.2)
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun a b hab => ?_
    have := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext this)
  omega

/-! ### The Pauli group -/

lemma pauliGroup_form {n : ℕ} (V : Matrix.unitaryGroup (Qubits n) ℂ) (hV : V ∈ pauliGroup n) :
    ∃ r : ℂ, ∃ x : Lab n, r ≠ 0 ∧ (V : Matrix (Qubits n) (Qubits n) ℂ) = r • W x := by
  unfold pauliGroup at hV
  induction hV using Subgroup.closure_induction with
  | mem U hU =>
    obtain ⟨P, hP⟩ := hU
    obtain ⟨x, hx⟩ := letters_surj P.ops
    exact ⟨_, x, pow_ne_zero _ Complex.I_ne_zero, by rw [hP, toMatrix_eq, hx]⟩
  | one => exact ⟨1, 0, one_ne_zero, by simp [W_zero]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨r, x, hr, ha⟩ := ha
    obtain ⟨s, y, hs, hb⟩ := hb
    refine ⟨r * s * cc x y, x + y, mul_ne_zero (mul_ne_zero hr hs) (cc_ne _ _), ?_⟩
    change (a : Matrix (Qubits n) (Qubits n) ℂ) * (b : Matrix (Qubits n) (Qubits n) ℂ) = _
    rw [ha, hb, smul_mul_smul_comm, W_mul, smul_smul]
  | inv a _ ha =>
    obtain ⟨r, x, hr, ha⟩ := ha
    refine ⟨r⁻¹, x, inv_ne_zero hr, ?_⟩
    have h1 : (a : Matrix (Qubits n) (Qubits n) ℂ) * (r⁻¹ • W x) = 1 := by
      rw [ha, smul_mul_smul_comm, W_sq, mul_inv_cancel₀ hr, one_smul]
    have h2 : ((a⁻¹ : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ)
        * (a : Matrix (Qubits n) (Qubits n) ℂ) = 1 := by
      change ((a⁻¹ * a : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ) = 1
      rw [inv_mul_cancel]; rfl
    calc _ = ((a⁻¹ : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ)
            * ((a : Matrix (Qubits n) (Qubits n) ℂ) * (r⁻¹ • W x)) := by rw [h1, Matrix.mul_one]
      _ = r⁻¹ • W x := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

noncomputable def Wu {n : ℕ} (x : Lab n) : Matrix.unitaryGroup (Qubits n) ℂ := ⟨W x, W_unitary x⟩

lemma Wu_mem {n : ℕ} (x : Lab n) : Wu x ∈ pauliGroup n := by
  refine Subgroup.subset_closure ⟨⟨0, fun i => letter (x.1 i) (x.2 i)⟩, ?_⟩
  rfl

/-- A Clifford conjugates each Pauli word to a signed Pauli word. -/
lemma conj_word {n : ℕ} (C : Matrix.unitaryGroup (Qubits n) ℂ) (hC : C ∈ Clifford.normalizer n)
    (x : Lab n) : ∃ r : ℂ, ∃ x' : Lab n, r * r = 1 ∧
      (C : Matrix (Qubits n) (Qubits n) ℂ) * W x * star (C : Matrix (Qubits n) (Qubits n) ℂ)
        = r • W x' := by
  have h : C * Wu x * C⁻¹ ∈ pauliGroup n :=
    (Subgroup.mem_normalizer_iff.1 hC (Wu x)).1 (Wu_mem x)
  obtain ⟨r, x', _, e⟩ := pauliGroup_form _ h
  have e' : (C : Matrix (Qubits n) (Qubits n) ℂ) * W x * star (C : Matrix (Qubits n) (Qubits n) ℂ)
      = r • W x' := e
  refine ⟨r, x', ?_, e'⟩
  have hC1 : star (C : Matrix (Qubits n) (Qubits n) ℂ) * (C : Matrix (Qubits n) (Qubits n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 C.2
  have hC2 : (C : Matrix (Qubits n) (Qubits n) ℂ) * star (C : Matrix (Qubits n) (Qubits n) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 C.2
  have sq : (r • W x') * (r • W x') = 1 := by
    rw [← e']
    set c := (C : Matrix (Qubits n) (Qubits n) ℂ)
    calc c * W x * star c * (c * W x * star c)
        = c * W x * (star c * c) * W x * star c := by simp only [Matrix.mul_assoc]
      _ = c * (W x * W x) * star c := by rw [hC1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [W_sq, Matrix.mul_one, hC2]
  rw [smul_mul_smul_comm, W_sq] at sq
  have := congrFun (congrFun sq (fun _ => false)) (fun _ => false)
  simpa using this

/-! ### Clause 2 -/

lemma stabDim_le_clifford {n : ℕ} (C : Matrix.unitaryGroup (Qubits n) ℂ)
    (hC : C ∈ Clifford.normalizer n) (ψ : EuclideanSpace ℂ (Qubits n)) :
    stabDim ψ ≤ stabDim (act (C : Matrix (Qubits n) (Qubits n) ℂ) ψ) := by
  classical
  set c := (C : Matrix (Qubits n) (Qubits n) ℂ) with hc
  have hC1 : star c * c = 1 := Matrix.mem_unitaryGroup_iff'.1 C.2
  have hC2 : c * star c = 1 := Matrix.mem_unitaryGroup_iff.1 C.2
  choose r f hr hf using fun x => conj_word C hC x
  rw [← hc] at hf
  have hcW : ∀ x, c * W x = (r x • W (f x)) * c := by
    intro x
    rw [← hf x, Matrix.mul_assoc _ (star c), hC1, Matrix.mul_one]
  have hmaps : ∀ x, Fix ψ x → Fix (act c ψ) (f x) := by
    intro x hx
    obtain ⟨e, he, hx⟩ := (pm_iff _ _).1 hx
    refine (pm_iff _ _).2 ⟨r x * e, ?_, ?_⟩
    · linear_combination e * e * hr x + he
    · have h1 : act (c * W x) ψ = e • act c ψ := by rw [act_mul, hx, act_vsmul]
      rw [hcW, act_mul, act_smul] at h1
      rw [mul_smul, ← h1, smul_smul, hr, one_smul]
  have hinj : Function.Injective f := by
    intro x y hxy
    have key : c * W x * star c = (r x * r y) • (c * W y * star c) := by
      rw [hf, hf, smul_smul, mul_assoc, hr, mul_one, hxy]
    have cancel : ∀ M : Matrix (Qubits n) (Qubits n) ℂ, star c * (c * M * star c) * c = M := by
      intro M
      calc star c * (c * M * star c) * c = (star c * c) * M * (star c * c) := by
            simp only [Matrix.mul_assoc]
        _ = M := by rw [hC1, Matrix.one_mul, Matrix.mul_one]
    have := congrArg (fun M => star c * M * c) key
    simp only [Matrix.mul_smul, Matrix.smul_mul, cancel] at this
    exact W_smul_inj x y _ this
  rw [stabDim_eq, stabDim_eq]
  have card : Fintype.card (L ψ) ≤ Fintype.card (L (act c ψ)) :=
    Fintype.card_le_of_injective (fun v => (⟨f v.1, hmaps _ v.2⟩ : L (act c ψ)))
      (fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab)))
  rw [Module.card_eq_pow_finrank (K := ZMod 2), Module.card_eq_pow_finrank (K := ZMod 2) (V := L (act c ψ)),
    ZMod.card] at card
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 card

lemma stabDim_clifford {n : ℕ} (C : Matrix.unitaryGroup (Qubits n) ℂ)
    (hC : C ∈ Clifford.normalizer n) (ψ : EuclideanSpace ℂ (Qubits n)) :
    stabDim (act (C : Matrix (Qubits n) (Qubits n) ℂ) ψ) = stabDim ψ := by
  refine le_antisymm ?_ (stabDim_le_clifford C hC ψ)
  have := stabDim_le_clifford C⁻¹ (inv_mem hC) (act (C : Matrix (Qubits n) (Qubits n) ℂ) ψ)
  have h : ((C⁻¹ : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ)
      * (C : Matrix (Qubits n) (Qubits n) ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.1 C.2
  rwa [← act_mul, h, act_one'] at this

/-! ### Clause 4 -/

noncomputable def K {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (o : Fin n → Pauli) [DecidablePred (· ∈ Set.range w)] :
    Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun y z => M (y ∘ w) (z ∘ w) *
    ∏ q, if q ∈ Set.range w then 1 else (o q).mat (y q) (z q)

lemma one_apply_I (s t : Bool) : Pauli.I.mat s t = if s = t then 1 else 0 := by
  simp [Pauli.mat, Matrix.one_apply]

lemma off_prod {k n : ℕ} (w : Fin k ↪ Fin n) (o : Fin n → Pauli)
    [DecidablePred (· ∈ Set.range w)] (ho : ∀ q ∈ Set.range w, o q = Pauli.I) (y z : Qubits n) :
    pauliOps o y z = (if ∀ q ∈ Set.range w, y q = z q then 1 else 0) *
      ∏ q, if q ∈ Set.range w then 1 else (o q).mat (y q) (z q) := by
  rw [pauliOps_apply]
  split_ifs with h
  · rw [one_mul]
    refine Finset.prod_congr rfl fun q _ => ?_
    split_ifs with hq
    · rw [ho q hq, one_apply_I, if_pos (h q hq)]
    · rfl
  · rw [zero_mul]
    push Not at h
    obtain ⟨q, hq, hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [ho q hq, one_apply_I, if_neg hne])

lemma embed_mul_off {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (o : Fin n → Pauli) [DecidablePred (· ∈ Set.range w)]
    (ho : ∀ q ∈ Set.range w, o q = Pauli.I) :
    embedOp M w * pauliOps o = K M w o := by
  ext y z
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun q => if q ∈ Set.range w then z q else y q)]
  · have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = (if a ∈ Set.range w then z a else y a) :=
      fun a ha => by rw [if_neg ha]
    have h2 : (fun q => if q ∈ Set.range w then z q else y q) ∘ w = z ∘ w := by
      funext a; simp
    rw [off_prod w o ho, if_pos (fun q hq => by rw [if_pos hq])]
    simp only [embedOp, Matrix.of_apply, K]
    rw [if_pos h1, h2, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun q _ => ?_
    split_ifs <;> rfl
  · intro u _ hu
    rw [off_prod w o ho]
    simp only [embedOp, Matrix.of_apply]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = u a
    · by_cases h2 : ∀ q ∈ Set.range w, u q = z q
      · exfalso
        apply hu
        funext q
        split_ifs with hq
        · exact h2 q hq
        · exact (h1 q hq).symm
      · rw [if_neg h2, zero_mul, mul_zero]
    · rw [if_neg h1, zero_mul]
  · simp

lemma off_mul_embed {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (o : Fin n → Pauli) [DecidablePred (· ∈ Set.range w)]
    (ho : ∀ q ∈ Set.range w, o q = Pauli.I) :
    pauliOps o * embedOp M w = K M w o := by
  have h := congrArg star (embed_mul_off (star M) w o ho)
  rw [star_mul, pauliOps_star, embedOp_star, star_star] at h
  rw [h]
  ext y z
  simp only [Matrix.star_apply, K, Matrix.of_apply, star_mul', star_star, star_prod]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  split_ifs
  · exact star_one _
  · exact pauli_herm _ _ _

lemma pauliOps_split {k n : ℕ} (w : Fin k ↪ Fin n) (o o' : Fin n → Pauli) (o2 : Fin k → Pauli)
    [DecidablePred (· ∈ Set.range w)] (h1 : ∀ a, o (w a) = o2 a)
    (h2 : ∀ q, q ∉ Set.range w → o q = o' q) :
    pauliOps o = K (pauliOps o2) w o' := by
  ext y z
  simp only [K, Matrix.of_apply, pauliOps_apply]
  have hw : ∏ a, (o2 a).mat ((y ∘ w) a) ((z ∘ w) a)
      = ∏ q, if q ∈ Set.range w then (o q).mat (y q) (z q) else 1 := by
    rw [← Finset.prod_filter]
    have : Finset.univ.filter (· ∈ Set.range w) = Finset.univ.image w := by
      ext q; simp
    rw [this, Finset.prod_image (fun a _ b _ h => w.injective h)]
    exact Finset.prod_congr rfl fun a _ => by rw [h1]; rfl
  rw [hw, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  split_ifs with hq
  · rw [mul_one]
  · rw [one_mul, h2 q hq]

lemma ipow_neg (c : ZMod 4) (r : ℂ) (hr : r * r = 1) :
    ∃ c' : ZMod 4, Complex.I ^ c'.val = Complex.I ^ c.val * r := by
  rcases mul_self_eq_one_iff.1 hr with rfl | rfl
  · exact ⟨c, by rw [mul_one]⟩
  · refine ⟨c + 2, ?_⟩
    have h4 : ∀ m : ℕ, Complex.I ^ (m % 4) = Complex.I ^ m := fun m =>
      (pow_eq_pow_mod m Complex.I_pow_four).symm
    have h2 : (2 : ZMod 4).val = 2 := rfl
    rw [ZMod.val_add, h2, h4, pow_add, Complex.I_sq]

lemma conj_embed_mem {k n : ℕ} (C : Matrix.unitaryGroup (Qubits k) ℂ)
    (hC : C ∈ Clifford.normalizer k) (w : Fin k ↪ Fin n)
    (V : Matrix.unitaryGroup (Qubits n) ℂ)
    (hV : (V : Matrix (Qubits n) (Qubits n) ℂ) = embedOp (C : Matrix (Qubits k) (Qubits k) ℂ) w)
    (U : Matrix.unitaryGroup (Qubits n) ℂ) (hU : U ∈ pauliGroup n) :
    V * U * V⁻¹ ∈ pauliGroup n := by
  classical
  have key : pauliGroup n ≤ (pauliGroup n).comap (MulAut.conj V).toMonoidHom := by
    conv_lhs => unfold pauliGroup
    rw [Subgroup.closure_le]
    rintro U ⟨P, hP⟩
    change V * U * V⁻¹ ∈ pauliGroup n
    set c := (C : Matrix (Qubits k) (Qubits k) ℂ) with hc
    set o' : Fin n → Pauli := fun q => if q ∈ Set.range w then Pauli.I else P.ops q with ho'
    have ho : ∀ q ∈ Set.range w, o' q = Pauli.I := fun q hq => by simp only [ho', if_pos hq]
    obtain ⟨x, hx⟩ := letters_surj (P.ops ∘ w)
    obtain ⟨r, x', hr, hconj⟩ := conj_word C hC x
    rw [← hc, ← hx] at hconj
    set o2 : Fin k → Pauli := fun i => letter (x'.1 i) (x'.2 i) with ho2
    have hW : W x' = pauliOps o2 := rfl
    rw [hW] at hconj
    set o'' : Fin n → Pauli := fun q => if h : ∃ a, w a = q then o2 h.choose else P.ops q with ho''
    have h1 : ∀ a, o'' (w a) = o2 a := by
      intro a
      have h : ∃ b, w b = w a := ⟨a, rfl⟩
      simp only [ho'', dif_pos h]
      rw [w.injective h.choose_spec]
    have h2 : ∀ q, q ∉ Set.range w → o'' q = o' q := by
      intro q hq
      have : ¬ ∃ a, w a = q := hq
      simp only [ho'', dif_neg this, ho', if_neg hq]
    have hdec : pauliOps P.ops = embedOp (pauliOps (P.ops ∘ w)) w * pauliOps o' := by
      rw [embed_mul_off _ _ _ ho]
      exact pauliOps_split w P.ops o' (P.ops ∘ w) (fun a => rfl)
        (fun q hq => by simp only [ho', if_neg hq])
    have hnew : embedOp (pauliOps o2) w * pauliOps o' = pauliOps o'' := by
      rw [embed_mul_off _ _ _ ho]
      exact (pauliOps_split w o'' o' o2 h1 h2).symm
    have hcomm : pauliOps o' * star (embedOp c w) = star (embedOp c w) * pauliOps o' := by
      rw [embedOp_star, off_mul_embed _ _ _ ho, embed_mul_off _ _ _ ho]
    have hVV : embedOp c w * star (embedOp c w) = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (embedOp_unitary C.2 w)
    have main : embedOp c w * pauliOps P.ops * star (embedOp c w) = r • pauliOps o'' := by
      calc embedOp c w * pauliOps P.ops * star (embedOp c w)
          = embedOp c w * embedOp (pauliOps (P.ops ∘ w)) w
              * (pauliOps o' * star (embedOp c w)) := by
            rw [hdec]; simp only [Matrix.mul_assoc]
        _ = (embedOp c w * embedOp (pauliOps (P.ops ∘ w)) w * star (embedOp c w))
              * pauliOps o' := by rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = embedOp (r • pauliOps o2) w * pauliOps o' := by
            rw [embedOp_star, ← embedOp_mul_eq, ← embedOp_mul_eq, hconj]
        _ = r • pauliOps o'' := by rw [embedOp_smul, Matrix.smul_mul, hnew]
    obtain ⟨c', hc'⟩ := ipow_neg P.phase r hr
    refine Subgroup.subset_closure ⟨⟨c', o''⟩, ?_⟩
    change (V : Matrix (Qubits n) (Qubits n) ℂ) * (U : Matrix (Qubits n) (Qubits n) ℂ)
      * star (V : Matrix (Qubits n) (Qubits n) ℂ) = _
    rw [hV, hP, toMatrix_eq, toMatrix_eq]
    dsimp only
    rw [Matrix.mul_smul, Matrix.smul_mul, main, smul_smul, hc']
  exact key hU

lemma embed_normalizer {k n : ℕ} (C : Matrix.unitaryGroup (Qubits k) ℂ)
    (hC : C ∈ Clifford.normalizer k) (w : Fin k ↪ Fin n) :
    ∃ V ∈ Clifford.normalizer n, (V : Matrix (Qubits n) (Qubits n) ℂ)
      = embedOp (C : Matrix (Qubits k) (Qubits k) ℂ) w := by
  set V : Matrix.unitaryGroup (Qubits n) ℂ := ⟨embedOp C.1 w, embedOp_unitary C.2 w⟩ with hV
  refine ⟨V, ?_, rfl⟩
  have hinv : ((V⁻¹ : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ)
      = embedOp ((C⁻¹ : Matrix.unitaryGroup (Qubits k) ℂ) : Matrix (Qubits k) (Qubits k) ℂ) w := by
    change star (embedOp C.1 w) = embedOp (star C.1) w
    rw [embedOp_star]
  refine Subgroup.mem_normalizer_iff.2 fun U => ⟨fun hU => ?_, fun hU => ?_⟩
  · exact conj_embed_mem C hC w V rfl U hU
  · have := conj_embed_mem C⁻¹ (inv_mem hC) w V⁻¹ hinv _ hU
    have e : V⁻¹ * (V * U * V⁻¹) * V⁻¹⁻¹ = U := by group
    rwa [e] at this

lemma nextWire_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : nextWire i ≠ i := by
  intro h
  have := congrArg Fin.val h
  have hi := i.isLt
  unfold nextWire at this
  split_ifs at this with h1
  · simp at this
  · simp at this; omega

lemma edge_clifford {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (C : Clifford.normalizer 2) :
    ∃ V ∈ Clifford.normalizer n, (V : QMat n) = edgeLift i C.val.val := by
  have hne := nextWire_ne hn i
  let w : Fin 2 ↪ Fin n := ⟨fun j => if j.val = 0 then i else nextWire i, by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢
    · exact hne h.symm
    · exact hne h⟩
  obtain ⟨V, hV, e⟩ := embed_normalizer C.1 C.2 w
  refine ⟨V, hV, ?_⟩
  rw [e]
  ext x y
  simp only [embedOp, Matrix.of_apply, edgeLift]
  have hc : (∀ a : Fin n, a ∉ Set.range w → x a = y a) ↔
      (∀ q, q ≠ i → q ≠ nextWire i → x q = y q) := by
    constructor
    · intro h q h1 h2
      refine h q ?_
      rintro ⟨j, hj⟩
      change (if j.val = 0 then i else nextWire i) = q at hj
      split_ifs at hj
      · exact h1 hj.symm
      · exact h2 hj.symm
    · intro h q hq
      exact h q (fun e => hq ⟨0, by rw [e]; rfl⟩) (fun e => hq ⟨1, by rw [e]; rfl⟩)
  have hx : ∀ x : Qubits n, x ∘ w = fun j : Fin 2 => if j.val = 0 then x i else x (nextWire i) := by
    intro x
    funext j
    change x (if j.val = 0 then i else nextWire i) = _
    split_ifs <;> rfl
  rw [hx, hx]
  exact if_congr hc rfl rfl

lemma firstWire_eq {n : ℕ} (h : 0 < n) (U : QMat 1) :
    firstWireLift n U = embedOp (k := 1) U
      ⟨fun _ => ⟨0, h⟩, fun a b _ => Subsingleton.elim a b⟩ := by
  ext x y
  simp only [firstWireLift, dif_pos h, embedOp, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · intro hq a ha
    refine hq a fun e => ha ⟨0, ?_⟩
    exact Fin.ext e.symm
  · intro hq a ha
    refine hq a ?_
    rintro ⟨_, e⟩
    exact ha (by rw [← e]; rfl)

end QuantumHMMR.Dev.Eq20

namespace QuantumHMMR

open QuantumHMMR.Dev.Eq20

theorem chk_eq_20 (n : ℕ) :
    stabDim (zeroKet n) = n ∧
    (∀ C ∈ Clifford.normalizer n, ∀ ψ : EuclideanSpace ℂ (Qubits n),
      stabDim (act (C : QMat n) ψ) = stabDim ψ) ∧
    (∀ (i : Fin n) (φ : ℝ) (ψ : EuclideanSpace ℂ (Qubits n)),
      stabDim ψ ≤ stabDim (act (embedOp (k := 1) (rotZ φ)
        ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩) ψ) + 1) ∧
    (2 ≤ n → ∀ (i : Fin n) (C : Clifford.normalizer 2),
      ∃ V ∈ Clifford.normalizer n, (V : QMat n) = edgeLift i C.val.val) ∧
    (2 ≤ n → ∀ (h : ℕ) (w : List ((Fin n × Clifford.normalizer 2) ⊕ ℝ)),
      (w.filter Sum.isRight).length ≤ h →
      n - h ≤ stabDim (act ((w.map fun u => Sum.elim (fun e => edgeLift e.1 e.2.val.val)
        (fun φ => firstWireLift n (rotZ φ)) u).reverse.prod) (zeroKet n))) := by
  refine ⟨stabDim_zeroKet n, fun C hC ψ => stabDim_clifford C hC ψ,
    fun i φ ψ => stabDim_rot i φ ψ _ (fun _ => rfl),
    fun hn i C => edge_clifford hn i C, fun hn h w hw => ?_⟩
  have key : ∀ w : List ((Fin n × Clifford.normalizer 2) ⊕ ℝ),
      n ≤ stabDim (act ((w.map fun u => Sum.elim (fun e => edgeLift e.1 e.2.val.val)
        (fun φ => firstWireLift n (rotZ φ)) u).reverse.prod) (zeroKet n))
        + (w.filter Sum.isRight).length := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      simp only [List.map_nil, List.reverse_nil, List.prod_nil, List.filter_nil,
        List.length_nil, Nat.add_zero, act_one', stabDim_zeroKet, le_refl]
    | append_singleton w u ih =>
      simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
        List.prod_cons, List.filter_append, List.length_append]
      rw [act_mul]
      rcases u with e | φ
      · obtain ⟨V, hV, eV⟩ := edge_clifford hn e.1 e.2
        simp only [Sum.elim_inl]
        rw [← eV, stabDim_clifford V hV]
        simpa using ih
      · simp only [Sum.elim_inr]
        rw [firstWire_eq (by omega : 0 < n)]
        have := stabDim_rot (n := n) ⟨0, by omega⟩ φ
          (act ((w.map fun u => Sum.elim (fun e => edgeLift e.1 e.2.val.val)
            (fun φ => firstWireLift n (rotZ φ)) u).reverse.prod) (zeroKet n))
          ⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩ (fun _ => rfl)
        have h1 : (List.filter Sum.isRight
            [(Sum.inr φ : (Fin n × Clifford.normalizer 2) ⊕ ℝ)]).length = 1 := rfl
        rw [h1]
        omega
  have := key w
  omega

end QuantumHMMR

end

theorem solution : type_of% @QuantumHMMR.chk_eq_20 := @QuantumHMMR.chk_eq_20
