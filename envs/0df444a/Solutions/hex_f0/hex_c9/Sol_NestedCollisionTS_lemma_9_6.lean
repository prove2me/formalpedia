-- Prove2me | solution 1 for NestedCollisionTS.lemma_9_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:40:31.725333+00:00
-- url     : https://prove2.me/submissions/93d70f18-213a-4373-a799-73f66787b378

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Definitions.hex_a9.hex_9a.Def_NestedCollisionTS_Advice
import Definitions.hex_64.hex_57.Def_NestedCollisionTS_Capacity

set_option autoImplicit false

open NestedCollisionTS

namespace L96

open Matrix

variable {Q : Type} [Fintype Q] [DecidableEq Q] {M l n : ℕ}

/-! ### Two-sided runs -/

/-- One step run with the oracle `gA` on the ket side and `gB` on the bra side. -/
noncomputable def step2 (H : Fin M → Fin (2 ^ n)) (gA gB : Tup M l → Fin (2 ^ 1)) :
    QStep Q M l n 1 → Matrix Q Q ℂ → Matrix Q Q ℂ
  | .chan Φ, ρ => Φ.apply ρ
  | .qH p, ρ => p.phO H * ρ * (p.phO H)ᴴ
  | .qG p, ρ => p.phO gA * ρ * (p.phO gB)ᴴ

/-- The two-sided run of a program. -/
noncomputable def run2 (H : Fin M → Fin (2 ^ n)) (gA gB : Tup M l → Fin (2 ^ 1))
    (prog : List (QStep Q M l n 1)) (ρ : Matrix Q Q ℂ) : Matrix Q Q ℂ :=
  prog.foldl (fun σ s => step2 H gA gB s σ) ρ

lemma runPhase_eq_run2 (H : Fin M → Fin (2 ^ n)) (g : Tup M l → Fin (2 ^ 1))
    (prog : List (QStep Q M l n 1)) (ρ : Matrix Q Q ℂ) : runPhase H g prog ρ = run2 H g g prog ρ := by
  unfold runPhase run2
  congr 1
  funext σ s
  cases s <;> rfl

/-- `|u⟩⟨v|`. -/
def outer {ι : Type} (u v : ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => u i * star (v j)

/-! ### Phase kick-back of the `HaO` write -/

lemma parity_fin2 : ∀ g r u : Fin (2 ^ 1),
    (g.val * (bxor r u).val) % 2 = (bdot u g + g.val * r.val) % 2 := by decide

lemma neg_one_pow_mod (a b : ℕ) (h : a % 2 = b % 2) : (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  rw [← Nat.mod_add_div a 2, ← Nat.mod_add_div b 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

lemma hadAmp_update (g : OutReg M l 1) (R : OutReg M l 1) (x : Tup M l) (u : Fin (2 ^ 1)) :
    hadAmp g (Function.update R x (bxor (R x) u)) = sgn u (g x) * hadAmp g R := by
  unfold hadAmp sgn
  have hs : ∀ R' : OutReg M l 1, ∑ t, (g t).val * (R' t).val =
      (g x).val * (R' x).val + ∑ t ∈ Finset.univ.erase x, (g t).val * (R' t).val := fun R' =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ x)).symm
  rw [hs, hs R]
  have he : ∑ t ∈ Finset.univ.erase x, (g t).val * ((Function.update R x (bxor (R x) u)) t).val =
      ∑ t ∈ Finset.univ.erase x, (g t).val * (R t).val := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  rw [he, Function.update_self, pow_add, pow_add]
  rw [neg_one_pow_mod _ _ (parity_fin2 (g x) (R x) u), pow_add]
  ring

lemma writeEquiv_had (p : Port Q (Tup M l) (Fin (2 ^ 1))) (gA gB : OutReg M l 1)
    (ρ : Matrix Q Q ℂ) :
    permMat (writeEquiv p) * Matrix.kronecker ρ (outer (hadAmp gA) (hadAmp gB)) *
        (permMat (writeEquiv p))ᴴ =
      Matrix.kronecker (p.phO gA * ρ * (p.phO gB)ᴴ) (outer (hadAmp gA) (hadAmp gB)) := by
  ext z z'
  -- `P Y Pᴴ` has entries `Y (σ⁻¹ z) (σ⁻¹ z')`
  have hP : ∀ (Y : Matrix (Q × OutReg M l 1) (Q × OutReg M l 1) ℂ) (a b : Q × OutReg M l 1),
      (permMat (writeEquiv p) * Y * (permMat (writeEquiv p))ᴴ) a b =
        Y ((writeEquiv p).symm a) ((writeEquiv p).symm b) := by
    intro Y a b
    rw [mul_apply, Finset.sum_eq_single ((writeEquiv p).symm b)]
    · rw [conjTranspose_apply]
      simp only [permMat, of_apply, Equiv.apply_symm_apply, if_true, star_one, mul_one]
      rw [mul_apply, Finset.sum_eq_single ((writeEquiv p).symm a)]
      · simp
      · intro c _ hc
        have : a ≠ writeEquiv p c := fun h => hc (by rw [h]; simp)
        simp [this]
      · simp
    · intro c _ hc
      rw [conjTranspose_apply]
      have : b ≠ writeEquiv p c := fun h => hc (by rw [h]; simp)
      simp [permMat, this]
    · simp
  rw [hP]
  obtain ⟨w, R⟩ := z
  obtain ⟨w', R'⟩ := z'
  have hsymm : ∀ a, (writeEquiv p).symm a = writeEquiv p a := fun a => rfl
  rw [hsymm, hsymm]
  simp only [Matrix.kronecker, kroneckerMap_apply, outer, of_apply, writeEquiv, Equiv.coe_fn_mk]
  rw [mul_apply, Finset.sum_eq_single w', mul_apply, Finset.sum_eq_single w]
  · simp only [Port.phO, diagonal_apply_eq, conjTranspose_apply]
    rcases h1 : p.e w with t | t <;> rcases h2 : p.e w' with t' | t'
    · simp only [h1, h2]
      rw [hadAmp_update, hadAmp_update, star_mul']
      have hs : star (sgn t'.2.1 (gB t'.1)) = sgn t'.2.1 (gB t'.1) := by
        unfold sgn; rw [star_pow, star_neg, star_one]
      rw [hs]; ring
    · simp only [h1, h2]
      rw [hadAmp_update]; simp; ring
    · simp only [h1, h2]
      rw [hadAmp_update, star_mul']
      have hs : star (sgn t'.2.1 (gB t'.1)) = sgn t'.2.1 (gB t'.1) := by
        unfold sgn; rw [star_pow, star_neg, star_one]
      rw [hs]; simp; ring
    · simp only [h1, h2]; simp
  · intro b _ hb; simp [Port.phO, diagonal_apply_ne _ (Ne.symm hb)]
  · simp
  · intro b _ hb
    rw [conjTranspose_apply]
    simp [Port.phO, diagonal_apply_ne _ (Ne.symm hb)]
  · simp


lemma sum_kron {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] (A : ι → Matrix α α ℂ)
    (X : Matrix β β ℂ) :
    Matrix.kronecker (∑ i, A i) X = ∑ i, Matrix.kronecker (A i) X := by
  ext a b
  simp only [Matrix.kronecker, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

lemma kron_conj {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (K ρ : Matrix α α ℂ)
    (X : Matrix β β ℂ) :
    Matrix.kronecker K (1 : Matrix β β ℂ) * Matrix.kronecker ρ X *
        (Matrix.kronecker K (1 : Matrix β β ℂ))ᴴ = Matrix.kronecker (K * ρ * Kᴴ) X := by
  simp only [Matrix.kronecker]
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

lemma write_had (H : Fin M → Fin (2 ^ n)) (gA gB : OutReg M l 1) (s : QStep Q M l n 1)
    (ρ : Matrix Q Q ℂ) :
    s.write H (Matrix.kronecker ρ (outer (hadAmp gA) (hadAmp gB))) =
      Matrix.kronecker (step2 H gA gB s ρ) (outer (hadAmp gA) (hadAmp gB)) := by
  cases s with
  | chan Φ =>
    simp only [QStep.write, Channel.applyLeft, step2, Channel.apply]
    rw [sum_kron]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact kron_conj _ _ _
  | qH p =>
    simp only [QStep.write, step2, conj]
    exact kron_conj _ _ _
  | qG p =>
    simp only [QStep.write, step2, conj]
    exact writeEquiv_had p gA gB ρ

lemma runWrite_had (H : Fin M → Fin (2 ^ n)) (gA gB : OutReg M l 1)
    (prog : List (QStep Q M l n 1)) (ρ : Matrix Q Q ℂ) :
    runWrite H prog (Matrix.kronecker ρ (outer (hadAmp gA) (hadAmp gB))) =
      Matrix.kronecker (run2 H gA gB prog ρ) (outer (hadAmp gA) (hadAmp gB)) := by
  unfold runWrite run2
  induction prog generalizing ρ with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.foldl_cons]
    rw [write_had, ih]


/-! ### Character sums on `R` -/

lemma univ_fin2 : (Finset.univ : Finset (Fin (2 ^ 1))) = {0, 1} := by decide

lemma sum_fin2 (F : Fin (2 ^ 1) → ℂ) : ∑ b, F b = F 0 + F 1 := by
  rw [univ_fin2, Finset.sum_pair (by decide)]

lemma val_add_ne : ∀ a b : Fin (2 ^ 1), a ≠ b → a.val + b.val = 1 := by decide

lemma val_one_fin2 : (1 : Fin (2 ^ 1)).val = 1 := rfl

lemma star_neg_one_pow (k : ℕ) : star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by
  rw [star_pow, star_neg, star_one]

lemma card_outReg : (Fintype.card (OutReg M l 1) : ℝ) = 2 ^ Fintype.card (Tup M l) := by
  rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring

lemma hadSum (g g' : OutReg M l 1) (i : Tup M l) :
    ∑ R : OutReg M l 1, (if (R i).val ≠ 0 then hadAmp g R * star (hadAmp g' R) else 0) =
      if (∀ j, j ≠ i → g j = g' j) then (1 / 2 : ℂ) * (-1 : ℂ) ^ ((g i).val + (g' i).val)
      else 0 := by
  set c : ℝ := (Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ with hc
  let e : Tup M l → Fin (2 ^ 1) → ℂ := fun t b =>
    (if t = i then (if b.val ≠ 0 then (1 : ℂ) else 0) else 1) *
      ((-1 : ℂ) ^ ((g t).val * b.val) * (-1 : ℂ) ^ ((g' t).val * b.val))
  have hterm : ∀ R : OutReg M l 1,
      (if (R i).val ≠ 0 then hadAmp g R * star (hadAmp g' R) else 0) =
        ((c : ℂ) ^ 2) * ∏ t, e t (R t) := by
    intro R
    simp only [e]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, Finset.prod_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
    unfold hadAmp
    rw [star_mul', star_neg_one_pow, ← hc]
    simp only [Complex.star_def, Complex.conj_ofReal]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hpi := Finset.prod_univ_sum (fun _ : Tup M l => (Finset.univ : Finset (Fin (2 ^ 1)))) e
  rw [Fintype.piFinset_univ] at hpi
  rw [← hpi]
  rw [← Finset.mul_prod_erase Finset.univ (fun t => ∑ b, e t b) (Finset.mem_univ i)]
  have hi : ∑ b, e i b = (-1 : ℂ) ^ ((g i).val + (g' i).val) := by
    rw [sum_fin2]; simp only [e, if_true, val_one_fin2]
    simp [pow_add]
  rw [hi]
  have hrest : ∀ t ∈ Finset.univ.erase i, ∑ b, e t b = if g t = g' t then 2 else 0 := by
    intro t ht
    have hti : t ≠ i := Finset.ne_of_mem_erase ht
    rw [sum_fin2]; simp only [e, if_neg hti, one_mul, val_one_fin2]
    simp only [Fin.val_zero, mul_zero, pow_zero, mul_one]
    by_cases hg : g t = g' t
    · rw [if_pos hg, hg, ← pow_add, ← two_mul, pow_mul]; norm_num
    · rw [if_neg hg, ← pow_add, val_add_ne _ _ hg]; norm_num
  rw [Finset.prod_congr rfl hrest]
  have hm : 1 ≤ Fintype.card (Tup M l) := Fintype.card_pos_iff.mpr ⟨i⟩
  have hc2 : ((c : ℂ) ^ 2) = 1 / 2 ^ Fintype.card (Tup M l) := by
    have hr : c ^ 2 = 1 / (2 : ℝ) ^ Fintype.card (Tup M l) := by
      rw [hc, card_outReg, inv_pow, Real.sq_sqrt (by positivity)]; ring
    rw [← Complex.ofReal_pow, hr]; push_cast; ring
  by_cases hall : ∀ j, j ≠ i → g j = g' j
  · rw [if_pos hall]
    rw [Finset.prod_congr rfl (fun t ht => if_pos (hall t (Finset.ne_of_mem_erase ht)))]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc2]
    have : (2 : ℂ) ^ Fintype.card (Tup M l) = 2 * 2 ^ (Fintype.card (Tup M l) - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    field_simp
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨j, hji, hj⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (if_neg hj)]
    ring


/-! ### Kraus paths -/

/-- The Kraus index type of a step. -/
def Kidx : QStep Q M l n 1 → Type
  | .chan Φ => Φ.ι
  | .qH _ => Unit
  | .qG _ => Unit

instance kidxFintype : (s : QStep Q M l n 1) → Fintype (Kidx s)
  | .chan Φ => show Fintype Φ.ι from inferInstance
  | .qH _ => show Fintype Unit from inferInstance
  | .qG _ => show Fintype Unit from inferInstance

/-- The Kraus operator of a step, with oracles `H` and `g`. -/
noncomputable def kop (H : Fin M → Fin (2 ^ n)) (g : Tup M l → Fin (2 ^ 1)) :
    (s : QStep Q M l n 1) → Kidx s → Matrix Q Q ℂ
  | .chan Φ, κ => Φ.K κ
  | .qH p, _ => p.phO H
  | .qG p, _ => p.phO g

lemma step2_eq (H : Fin M → Fin (2 ^ n)) (gA gB : Tup M l → Fin (2 ^ 1)) (s : QStep Q M l n 1)
    (ρ : Matrix Q Q ℂ) :
    step2 H gA gB s ρ = ∑ κ : Kidx s, kop H gA s κ * ρ * (kop H gB s κ)ᴴ := by
  cases s with
  | chan Φ => rfl
  | qH p =>
    show _ = ∑ κ : Unit, _
    rw [Fintype.sum_unique]; rfl
  | qG p =>
    show _ = ∑ κ : Unit, _
    rw [Fintype.sum_unique]; rfl

lemma phO_unitary' {X : Type} {k : ℕ} (p : Port Q X (Fin (2 ^ k))) (F : X → Fin (2 ^ k)) :
    (p.phO F)ᴴ * p.phO F = 1 := by
  unfold Port.phO
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext w
  simp only [Pi.star_apply]
  generalize p.e w = e
  cases e with
  | inl t =>
    simp only [sgn]
    rw [star_pow, star_neg, star_one, ← mul_pow]
    simp
  | inr _ => simp

lemma kop_tp (H : Fin M → Fin (2 ^ n)) (g : Tup M l → Fin (2 ^ 1)) (s : QStep Q M l n 1) :
    ∑ κ : Kidx s, (kop H g s κ)ᴴ * kop H g s κ = 1 := by
  cases s with
  | chan Φ => exact Φ.tp
  | qH p =>
    show ∑ κ : Unit, _ = _
    rw [Fintype.sum_unique]; exact phO_unitary' p H
  | qG p =>
    show ∑ κ : Unit, _ = _
    rw [Fintype.sum_unique]; exact phO_unitary' p g

/-- Kraus paths of a program. -/
def Path : List (QStep Q M l n 1) → Type
  | [] => Unit
  | s :: rest => Kidx s × Path rest

instance pathFintype : (prog : List (QStep Q M l n 1)) → Fintype (Path prog)
  | [] => show Fintype Unit from inferInstance
  | s :: rest => @instFintypeProd _ _ (kidxFintype s) (pathFintype rest)

/-- The operator of a Kraus path. -/
noncomputable def Wop (H : Fin M → Fin (2 ^ n)) (g : Tup M l → Fin (2 ^ 1)) :
    (prog : List (QStep Q M l n 1)) → Path prog → Matrix Q Q ℂ
  | [], _ => 1
  | s :: rest, κ => Wop H g rest κ.2 * kop H g s κ.1

lemma run2_eq (H : Fin M → Fin (2 ^ n)) (gA gB : Tup M l → Fin (2 ^ 1))
    (prog : List (QStep Q M l n 1)) (ρ : Matrix Q Q ℂ) :
    run2 H gA gB prog ρ = ∑ κ : Path prog, Wop H gA prog κ * ρ * (Wop H gB prog κ)ᴴ := by
  induction prog generalizing ρ with
  | nil =>
    show ρ = ∑ κ : Unit, _
    rw [Fintype.sum_unique]; simp [Wop]
  | cons s rest ih =>
    show run2 H gA gB rest (step2 H gA gB s ρ) = ∑ κ : Kidx s × Path rest, _
    rw [ih, step2_eq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun κr _ => ?_
    rw [Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κs _ => ?_
    simp only [Wop, conjTranspose_mul, Matrix.mul_assoc]

lemma Wop_tp (H : Fin M → Fin (2 ^ n)) (g : Tup M l → Fin (2 ^ 1))
    (prog : List (QStep Q M l n 1)) :
    ∑ κ : Path prog, (Wop H g prog κ)ᴴ * Wop H g prog κ = 1 := by
  induction prog with
  | nil =>
    show ∑ κ : Unit, _ = _
    rw [Fintype.sum_unique]; simp [Wop]
  | cons s rest ih =>
    show ∑ κ : Kidx s × Path rest, _ = _
    rw [Fintype.sum_prod_type]
    have e : ∀ κs : Kidx s, ∑ κr : Path rest,
        (Wop H g (s :: rest) (κs, κr))ᴴ * Wop H g (s :: rest) (κs, κr) =
          (kop H g s κs)ᴴ * kop H g s κs := by
      intro κs
      simp only [Wop, conjTranspose_mul]
      have : ∀ κr : Path rest, (kop H g s κs)ᴴ * (Wop H g rest κr)ᴴ *
          (Wop H g rest κr * kop H g s κs) =
          (kop H g s κs)ᴴ * ((Wop H g rest κr)ᴴ * Wop H g rest κr) * kop H g s κs := by
        intro κr; simp only [Matrix.mul_assoc]
      simp_rw [this]
      rw [← Finset.sum_mul, ← Finset.mul_sum, ih, Matrix.mul_one]
    simp_rw [e]
    exact kop_tp H g s


/-! ### Minkowski and trace preservation on vectors -/

lemma minkowski {J : Type} [Fintype J] (u v : J → ℂ) :
    Real.sqrt (∑ j, Complex.normSq (u j + v j)) ≤
      Real.sqrt (∑ j, Complex.normSq (u j)) + Real.sqrt (∑ j, Complex.normSq (v j)) := by
  set A := ∑ j, Complex.normSq (u j)
  set B := ∑ j, Complex.normSq (v j)
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hcs : ∑ j, ‖u j‖ * ‖v j‖ ≤ Real.sqrt A * Real.sqrt B := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖u j‖) (fun j => ‖v j‖)
    simp only [Complex.sq_norm] at this
    exact this
  have hre : ∀ j, (u j * (starRingEnd ℂ) (v j)).re ≤ ‖u j‖ * ‖v j‖ := by
    intro j
    calc (u j * (starRingEnd ℂ) (v j)).re ≤ ‖u j * (starRingEnd ℂ) (v j)‖ := Complex.re_le_norm _
      _ = ‖u j‖ * ‖v j‖ := by rw [norm_mul, Complex.norm_conj]
  have hsum : ∑ j, Complex.normSq (u j + v j) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    simp_rw [Complex.normSq_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ j, (u j * (starRingEnd ℂ) (v j)).re ≤ ∑ j, ‖u j‖ * ‖v j‖ :=
      Finset.sum_le_sum fun j _ => hre j
    have e : (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
      rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
    rw [e]
    linarith
  calc Real.sqrt (∑ j, Complex.normSq (u j + v j)) ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (by positivity)

lemma normSq_sum_eq_dot {J : Type} [Fintype J] (y : J → ℂ) :
    ((∑ j, Complex.normSq (y j) : ℝ) : ℂ) = star y ⬝ᵥ y := by
  unfold dotProduct
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

lemma tp_norm {K J : Type} [Fintype K] [Fintype J] [DecidableEq J] (W : K → Matrix J J ℂ)
    (h : ∑ k, (W k)ᴴ * W k = 1) (x : J → ℂ) :
    ∑ k, ∑ q, Complex.normSq ((W k *ᵥ x) q) = ∑ q, Complex.normSq (x q) := by
  apply Complex.ofReal_injective
  push_cast
  have e : ∀ k, ((∑ q, Complex.normSq ((W k *ᵥ x) q) : ℝ) : ℂ) =
      star x ⬝ᵥ (((W k)ᴴ * W k) *ᵥ x) := by
    intro k
    rw [normSq_sum_eq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have e' : ∀ k, (∑ q, (Complex.normSq ((W k *ᵥ x) q) : ℂ)) =
      ((∑ q, Complex.normSq ((W k *ᵥ x) q) : ℝ) : ℂ) := by intro k; push_cast; rfl
  simp_rw [e', e]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, h, Matrix.one_mulVec]
  rw [← normSq_sum_eq_dot]
  push_cast; rfl


/-! ### Concatenation and the hybrid argument -/

/-- Splitting a Kraus path of a concatenation. -/
def pathAppend : (A B : List (QStep Q M l n 1)) → Path (A ++ B) ≃ Path A × Path B
  | [], B =>
    { toFun := fun κ => ((), κ)
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun p => by cases p; rfl }
  | s :: A, B =>
    { toFun := fun κ => ((κ.1, (pathAppend A B κ.2).1), (pathAppend A B κ.2).2)
      invFun := fun p => (p.1.1, (pathAppend A B).symm (p.1.2, p.2))
      left_inv := fun κ => by
        obtain ⟨a, b⟩ := κ
        show (a, (pathAppend A B).symm ((pathAppend A B) b)) = (a, b)
        rw [Equiv.symm_apply_apply]
      right_inv := fun p => by
        obtain ⟨⟨a, b⟩, c⟩ := p
        simp }

lemma Wop_append (H : Fin M → Fin (2 ^ n)) (g : Tup M l → Fin (2 ^ 1))
    (A B : List (QStep Q M l n 1)) (κ : Path (A ++ B)) :
    Wop H g (A ++ B) κ = Wop H g B (pathAppend A B κ).2 * Wop H g A (pathAppend A B κ).1 := by
  induction A with
  | nil => simp [Wop, pathAppend]
  | cons s A ih =>
    show Wop H g (A ++ B) κ.2 * kop H g s κ.1 = _
    rw [ih, Matrix.mul_assoc]
    rfl

/-- The squared distance between the runs with `g0` and `g1`, over a family of input vectors. -/
noncomputable def Dist (H : Fin M → Fin (2 ^ n)) (g0 g1 : Tup M l → Fin (2 ^ 1))
    (prog : List (QStep Q M l n 1)) {I : Type} [Fintype I] (Ψ : I → Q → ℂ) : ℝ :=
  ∑ a, ∑ κ : Path prog, ∑ q, Complex.normSq (((Wop H g0 prog κ - Wop H g1 prog κ) *ᵥ Ψ a) q)

lemma Dist_nonneg (H : Fin M → Fin (2 ^ n)) (g0 g1 : Tup M l → Fin (2 ^ 1))
    (prog : List (QStep Q M l n 1)) {I : Type} [Fintype I] (Ψ : I → Q → ℂ) :
    0 ≤ Dist H g0 g1 prog Ψ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Complex.normSq_nonneg _

lemma hybrid (H : Fin M → Fin (2 ^ n)) (g0 g1 : Tup M l → Fin (2 ^ 1))
    (A B : List (QStep Q M l n 1)) {I : Type} [Fintype I] (Ψ : I → Q → ℂ) :
    Real.sqrt (Dist H g0 g1 (A ++ B) Ψ) ≤ Real.sqrt (Dist H g0 g1 A Ψ) +
      Real.sqrt (Dist H g0 g1 B (fun p : I × Path A => Wop H g1 A p.2 *ᵥ Ψ p.1)) := by
  let u : ((I × Path A) × Path B) × Q → ℂ := fun j =>
    (Wop H g0 B j.1.2 *ᵥ ((Wop H g0 A j.1.1.2 - Wop H g1 A j.1.1.2) *ᵥ Ψ j.1.1.1)) j.2
  let v : ((I × Path A) × Path B) × Q → ℂ := fun j =>
    ((Wop H g0 B j.1.2 - Wop H g1 B j.1.2) *ᵥ (Wop H g1 A j.1.1.2 *ᵥ Ψ j.1.1.1)) j.2
  have key : Dist H g0 g1 (A ++ B) Ψ = ∑ j, Complex.normSq (u j + v j) := by
    unfold Dist
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← (pathAppend A B).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun κA _ => Finset.sum_congr rfl fun κB _ =>
      Finset.sum_congr rfl fun q _ => ?_
    rw [Wop_append, Wop_append]
    simp only [Equiv.apply_symm_apply, u, v]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Pi.add_apply, ← Matrix.add_mulVec]
    congr 2
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hu : ∑ j, Complex.normSq (u j) = Dist H g0 g1 A Ψ := by
    unfold Dist
    simp only [Fintype.sum_prod_type, u]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun κA _ => ?_
    exact tp_norm (fun κB => Wop H g0 B κB) (Wop_tp H g0 B) _
  have hv : ∑ j, Complex.normSq (v j) =
      Dist H g0 g1 B (fun p : I × Path A => Wop H g1 A p.2 *ᵥ Ψ p.1) := by
    unfold Dist
    simp only [Fintype.sum_prod_type, v]
  rw [key, ← hu, ← hv]
  exact minkowski u v


/-! ### Many slices -/

lemma Dist_nil (H : Fin M → Fin (2 ^ n)) (g0 g1 : Tup M l → Fin (2 ^ 1)) {I : Type} [Fintype I]
    (Ψ : I → Q → ℂ) : Dist H g0 g1 ([] : List (QStep Q M l n 1)) Ψ = 0 := by
  unfold Dist
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun κ _ => Finset.sum_eq_zero
    fun q _ => ?_
  simp [Wop]

/-- The prefix of the first `k` slices. -/
def pre {L : ℕ} (segs : Fin L → List (QStep Q M l n 1)) (k : ℕ) : List (QStep Q M l n 1) :=
  ((List.ofFn segs).take k).flatten

lemma pre_succ {L : ℕ} (segs : Fin L → List (QStep Q M l n 1)) (k : ℕ) (hk : k < L) :
    pre segs (k + 1) = pre segs k ++ segs ⟨k, hk⟩ := by
  unfold pre
  rw [List.take_succ, List.flatten_append]
  congr 1
  have : (List.ofFn segs)[k]? = some (segs ⟨k, hk⟩) := by
    rw [List.getElem?_ofFn]; simp [hk]
  rw [this]
  simp

/-- The advice vectors after the first `t` slices with oracle `g`. -/
noncomputable def advVec (H : Fin M → Fin (2 ^ n)) (g : Tup M l → Fin (2 ^ 1)) (q0 : Q)
    {L : ℕ} (segs : Fin L → List (QStep Q M l n 1)) (t : ℕ) :
    Unit × Path (pre segs t) → Q → ℂ :=
  fun p => Wop H g (pre segs t) p.2 *ᵥ ket q0

lemma slices_bound (H : Fin M → Fin (2 ^ n)) (g0 g1 : Tup M l → Fin (2 ^ 1)) (q0 : Q)
    {L : ℕ} (segs : Fin L → List (QStep Q M l n 1)) :
    ∀ k, k ≤ L → Real.sqrt (Dist H g0 g1 (pre segs k) (fun _ : Unit => ket q0)) ≤
      ∑ t ∈ Finset.range k, (if h : t < L then
        Real.sqrt (Dist H g0 g1 (segs ⟨t, h⟩) (advVec H g1 q0 segs t)) else 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    have : pre segs 0 = [] := by simp [pre]
    rw [this, Dist_nil, Real.sqrt_zero]
    simp
  | succ k ih =>
    intro hk
    have hkL : k < L := hk
    rw [pre_succ segs k hkL, Finset.sum_range_succ, dif_pos hkL]
    refine le_trans (hybrid H g0 g1 _ _ _) ?_
    have := ih hkL.le
    exact add_le_add this (le_of_eq rfl)

lemma sq_sum_le (L : ℕ) (x : ℕ → ℝ) :
    (∑ t ∈ Finset.range L, x t) ^ 2 ≤ L * ∑ t ∈ Finset.range L, x t ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.range L) (f := x)
  simpa using this


/-! ### Linearity -/

lemma write_add (H : Fin M → Fin (2 ^ n)) (s : QStep Q M l n 1)
    (X Y : Matrix (Q × OutReg M l 1) (Q × OutReg M l 1) ℂ) :
    s.write H (X + Y) = s.write H X + s.write H Y := by
  cases s with
  | chan Φ =>
    simp only [QStep.write, Channel.applyLeft, Matrix.mul_add, Matrix.add_mul,
      Finset.sum_add_distrib]
  | qH p => simp only [QStep.write, conj, Matrix.mul_add, Matrix.add_mul]
  | qG p => simp only [QStep.write, conj, Matrix.mul_add, Matrix.add_mul]

lemma write_smul (H : Fin M → Fin (2 ^ n)) (s : QStep Q M l n 1) (c : ℂ)
    (X : Matrix (Q × OutReg M l 1) (Q × OutReg M l 1) ℂ) :
    s.write H (c • X) = c • s.write H X := by
  cases s with
  | chan Φ =>
    simp only [QStep.write, Channel.applyLeft, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum]
  | qH p => simp only [QStep.write, conj, Matrix.mul_smul, Matrix.smul_mul]
  | qG p => simp only [QStep.write, conj, Matrix.mul_smul, Matrix.smul_mul]

lemma write_zero (H : Fin M → Fin (2 ^ n)) (s : QStep Q M l n 1) :
    s.write H (0 : Matrix (Q × OutReg M l 1) (Q × OutReg M l 1) ℂ) = 0 := by
  have := write_smul H s 0 0
  simpa using this

/-- `runWrite` as an additive map. -/
noncomputable def runWriteHom (H : Fin M → Fin (2 ^ n)) (prog : List (QStep Q M l n 1)) :
    Matrix (Q × OutReg M l 1) (Q × OutReg M l 1) ℂ →+
      Matrix (Q × OutReg M l 1) (Q × OutReg M l 1) ℂ where
  toFun := runWrite H prog
  map_zero' := by
    unfold runWrite
    induction prog with
    | nil => rfl
    | cons s rest ih => simp only [List.foldl_cons, write_zero]; exact ih
  map_add' := by
    unfold runWrite
    induction prog with
    | nil => intro X Y; rfl
    | cons s rest ih => intro X Y; simp only [List.foldl_cons, write_add]; exact ih _ _

lemma runWrite_sum (H : Fin M → Fin (2 ^ n)) (prog : List (QStep Q M l n 1)) {ι : Type}
    (s : Finset ι) (X : ι → Matrix (Q × OutReg M l 1) (Q × OutReg M l 1) ℂ) :
    runWrite H prog (∑ i ∈ s, X i) = ∑ i ∈ s, runWrite H prog (X i) :=
  map_sum (runWriteHom H prog) X s

lemma runWrite_smul (H : Fin M → Fin (2 ^ n)) (prog : List (QStep Q M l n 1)) (c : ℂ)
    (X : Matrix (Q × OutReg M l 1) (Q × OutReg M l 1) ℂ) :
    runWrite H prog (c • X) = c • runWrite H prog X := by
  unfold runWrite
  induction prog generalizing X with
  | nil => rfl
  | cons s rest ih => simp only [List.foldl_cons, write_smul]; exact ih _

lemma kron_sum {ι α β : Type} [Fintype α] [Fintype β] (s : Finset ι) (A : Matrix α α ℂ)
    (X : ι → Matrix β β ℂ) :
    Matrix.kronecker A (∑ i ∈ s, X i) = ∑ i ∈ s, Matrix.kronecker A (X i) := by
  ext a b
  simp only [Matrix.kronecker, kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

lemma outer_sum {ι J : Type} [Fintype ι] (f g : ι → J → ℂ) :
    outer (∑ a, f a) (∑ b, g b) = ∑ a, ∑ b, outer (f a) (g b) := by
  ext i j
  simp only [outer, of_apply, Matrix.sum_apply, Finset.sum_apply, star_sum, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_comm


/-! ### Measuring `R_i` -/

lemma meas_kron (Y : Matrix Q Q ℂ) (u v : OutReg M l 1 → ℂ) (i : Tup M l) :
    ∑ z ∈ Finset.univ.filter (fun z : Q × OutReg M l 1 => (z.2 i).val ≠ 0),
        (Matrix.kronecker Y (outer u v)) z z =
      trace Y * ∑ R, (if (R i).val ≠ 0 then u R * star (v R) else 0) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  simp only [Matrix.kronecker, kroneckerMap_apply, outer, of_apply, diag_apply]
  split_ifs <;> simp

lemma W_outer {J : Type} [Fintype J] (A B : Matrix J J ℂ) (u v : J → ℂ) :
    A * outer u v * Bᴴ = outer (A *ᵥ u) (B *ᵥ v) := by
  ext i j
  simp only [outer, mul_apply, of_apply, conjTranspose_apply, mulVec, dotProduct, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma trace_outer {J : Type} [Fintype J] (u v : J → ℂ) :
    trace (outer u v) = ∑ q, u q * star (v q) := by
  simp [trace, outer]

lemma trace_run2 (H : Fin M → Fin (2 ^ n)) (a b : Tup M l → Fin (2 ^ 1))
    (prog : List (QStep Q M l n 1)) {I : Type} [Fintype I] (X : I → Q → ℂ) :
    trace (run2 H a b prog (∑ x, outer (X x) (X x))) =
      ∑ x, ∑ κ : Path prog, ∑ q, (Wop H a prog κ *ᵥ X x) q * star ((Wop H b prog κ *ᵥ X x) q) := by
  rw [run2_eq, trace_sum]
  have e : ∀ κ : Path prog, trace (Wop H a prog κ * (∑ x, outer (X x) (X x)) *
      (Wop H b prog κ)ᴴ) =
      ∑ x, ∑ q, (Wop H a prog κ *ᵥ X x) q * star ((Wop H b prog κ *ᵥ X x) q) := by
    intro κ
    rw [Matrix.mul_sum, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [W_outer, trace_outer]
  simp_rw [e]
  exact Finset.sum_comm


/-! ### The `FlipTest` state in the Hadamard basis -/

/-- `∏_{j ≠ x} 2^{-1/2} (-1)^{g_j R_j}`. -/
noncomputable def gmx (g : OutReg M l 1) (x : Tup M l) (R : OutReg M l 1) : ℂ :=
  ∏ j ∈ Finset.univ.erase x, ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ ((g j).val * (R j).val))

lemma hadAmp_eq (r : OutReg M l 1) (x : Tup M l) (R : OutReg M l 1) :
    hadAmp r R = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ ((r x).val * (R x).val) * gmx r x R := by
  unfold hadAmp gmx
  have hsq : Real.sqrt (Fintype.card (OutReg M l 1) : ℝ) = Real.sqrt 2 ^ Fintype.card (Tup M l) := by
    rw [card_outReg, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  rw [hsq, ← inv_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun t => (-1 : ℂ) ^ ((r t).val * (R t).val))
    (Finset.mem_univ x)]
  have hm : 1 ≤ Fintype.card (Tup M l) := Fintype.card_pos_iff.mpr ⟨x⟩
  have e : ((Real.sqrt 2)⁻¹ : ℝ) ^ Fintype.card (Tup M l) =
      (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹) ^ (Fintype.card (Tup M l) - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e]
  push_cast
  ring

lemma c_sq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 / 2 := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

/-- `g` with entry `i` flipped. -/
def gflip (g : OutReg M l 1) (i : Tup M l) : OutReg M l 1 := Function.update g i (bxor (g i) 1)

lemma gflip_self (g : OutReg M l 1) (i : Tup M l) : gflip g i i = bxor (g i) 1 := by
  unfold gflip; rw [Function.update_self]

lemma gflip_ne (g : OutReg M l 1) (i j : Tup M l) (h : j ≠ i) : gflip g i j = g j := by
  unfold gflip; rw [Function.update_of_ne h]

lemma gflip_gflip (g : OutReg M l 1) (i : Tup M l) : gflip (gflip g i) i = g := by
  funext j
  by_cases h : j = i
  · subst h; rw [gflip_self, gflip_self]
    exact (by decide : ∀ a : Fin (2 ^ 1), bxor (bxor a 1) 1 = a) _
  · rw [gflip_ne _ _ _ h, gflip_ne _ _ _ h]

lemma gmx_gflip (g : OutReg M l 1) (i : Tup M l) (R : OutReg M l 1) :
    gmx (gflip g i) i R = gmx g i R := by
  unfold gmx
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [gflip_ne _ _ _ (Finset.ne_of_mem_erase hj)]

lemma flip_par : ∀ a : Fin (2 ^ 1), a.val + (bxor a 1).val = 1 := by decide

lemma ghatMinus_dec (g : OutReg M l 1) (i : Tup M l) (R : OutReg M l 1) :
    ghatMinus g i R = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (hadAmp g R + hadAmp (gflip g i) R) := by
  rw [hadAmp_eq g i R, hadAmp_eq (gflip g i) i R, gmx_gflip, gflip_self]
  have hc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    have := c_sq
    rwa [Complex.star_def, Complex.conj_ofReal] at this
  unfold ghatMinus
  by_cases hR : (R i).val = 0
  · rw [if_pos hR, hR]
    simp only [mul_zero, pow_zero, mul_one]
    unfold gmx
    have : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ∏ j ∈ Finset.univ.erase i, ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ ((g j).val * (R j).val)) +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ∏ j ∈ Finset.univ.erase i, ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ ((g j).val * (R j).val)))
        = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * 2 *
          ∏ j ∈ Finset.univ.erase i, ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ ((g j).val * (R j).val)) := by
      ring
    rw [this, hc]; ring
  · rw [if_neg hR]
    have hR1 : (R i).val = 1 := by
      have : ∀ a : Fin (2 ^ 1), a.val ≠ 0 → a.val = 1 := by decide
      exact this _ hR
    rw [hR1, mul_one, mul_one]
    have hpar : (-1 : ℂ) ^ (g i).val + (-1 : ℂ) ^ (bxor (g i) 1).val = 0 := by
      have h1 := flip_par (g i)
      rcases (by decide : ∀ a : Fin (2 ^ 1), a.val = 0 ∨ a.val = 1) (g i) with h | h
      · rw [h] at h1 ⊢; rw [show (bxor (g i) 1).val = 1 by omega]; norm_num
      · rw [h] at h1 ⊢; rw [show (bxor (g i) 1).val = 0 by omega]; norm_num
    have : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ (g i).val *
        gmx g i R + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ (bxor (g i) 1).val * gmx g i R) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * gmx g i R *
          ((-1 : ℂ) ^ (g i).val + (-1 : ℂ) ^ (bxor (g i) 1).val) := by ring
    rw [this, hpar, mul_zero]


lemma hadSum_pair (g : OutReg M l 1) (i : Tup M l) (a b : Fin 2) :
    let G : Fin 2 → OutReg M l 1 := fun k => if k = 0 then g else gflip g i
    ∑ R : OutReg M l 1, (if (R i).val ≠ 0 then hadAmp (G a) R * star (hadAmp (G b) R) else 0) =
      if a = b then 1 / 2 else -(1 / 2) := by
  intro G
  rw [hadSum]
  have hagree : ∀ j, j ≠ i → G a j = G b j := by
    intro j hj
    simp only [G]
    split_ifs <;> simp [gflip_ne _ _ _ hj]
  rw [if_pos hagree]
  have hp : ∀ k : ℕ, (-1 : ℂ) ^ (k + k) = 1 := fun k => by rw [← two_mul, pow_mul]; norm_num
  fin_cases a <;> fin_cases b <;> simp [G, gflip_self, hp]
  · rw [flip_par]; norm_num
  · rw [add_comm, flip_par]; norm_num

lemma flip_prob (H : Fin M → Fin (2 ^ n)) (g : OutReg M l 1) (i : Tup M l)
    (seg : List (QStep Q M l n 1)) {I : Type} [Fintype I] (X : I → Q → ℂ) :
    (∑ z ∈ Finset.univ.filter (fun z : Q × OutReg M l 1 => (z.2 i).val ≠ 0),
        (runWrite H seg (Matrix.kronecker (∑ x, outer (X x) (X x)) (proj (ghatMinus g i)))
          z z).re) = (1 / 4) * Dist H (gflip g i) g seg X := by
  set ρ : Matrix Q Q ℂ := ∑ x, outer (X x) (X x) with hρ
  set h0 := hadAmp (M := M) (l := l) g
  set h1 := hadAmp (M := M) (l := l) (gflip g i)
  have hcc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    have := c_sq
    rwa [Complex.star_def, Complex.conj_ofReal] at this
  have hproj : proj (ghatMinus g i) =
      (1 / 2 : ℂ) • (outer h0 h0 + outer h0 h1 + outer h1 h0 + outer h1 h1) := by
    ext R R'
    simp only [proj, outer, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      ghatMinus_dec, star_mul', star_add, Complex.star_def, Complex.conj_ofReal, h0, h1]
    rw [← hcc]
    ring
  have hkron : ∀ (A B C D : Matrix (OutReg M l 1) (OutReg M l 1) ℂ),
      Matrix.kronecker ρ ((1 / 2 : ℂ) • (A + B + C + D)) = (1 / 2 : ℂ) •
        (Matrix.kronecker ρ A + Matrix.kronecker ρ B + Matrix.kronecker ρ C +
          Matrix.kronecker ρ D) := by
    intro A B C D
    ext a b
    simp only [Matrix.kronecker, kroneckerMap_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul]
    ring
  rw [hproj, hkron, runWrite_smul]
  have hadd : ∀ Y1 Y2 : Matrix (Q × OutReg M l 1) (Q × OutReg M l 1) ℂ,
      runWrite H seg (Y1 + Y2) = runWrite H seg Y1 + runWrite H seg Y2 :=
    fun Y1 Y2 => (runWriteHom H seg).map_add Y1 Y2
  rw [hadd, hadd, hadd, runWrite_had, runWrite_had, runWrite_had, runWrite_had]
  have hdiag : ∀ (Y1 Y2 Y3 Y4 : Matrix (Q × OutReg M l 1) (Q × OutReg M l 1) ℂ),
      (∑ z ∈ Finset.univ.filter (fun z : Q × OutReg M l 1 => (z.2 i).val ≠ 0),
        (((1 / 2 : ℂ) • (Y1 + Y2 + Y3 + Y4)) z z).re) =
      ((1 / 2 : ℂ) * ((∑ z ∈ Finset.univ.filter (fun z : Q × OutReg M l 1 => (z.2 i).val ≠ 0),
        Y1 z z) + (∑ z ∈ Finset.univ.filter (fun z : Q × OutReg M l 1 => (z.2 i).val ≠ 0), Y2 z z)
        + (∑ z ∈ Finset.univ.filter (fun z : Q × OutReg M l 1 => (z.2 i).val ≠ 0), Y3 z z)
        + (∑ z ∈ Finset.univ.filter (fun z : Q × OutReg M l 1 => (z.2 i).val ≠ 0), Y4 z z))).re := by
    intro Y1 Y2 Y3 Y4
    rw [← Complex.re_sum]
    congr 1
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hdiag, meas_kron, meas_kron, meas_kron, meas_kron]
  have hs := hadSum_pair g i
  simp only [] at hs
  have s00 := hs 0 0
  have s01 := hs 0 1
  have s10 := hs 1 0
  have s11 := hs 1 1
  simp only [Fin.isValue, if_true, one_ne_zero, if_false, zero_ne_one] at s00 s01 s10 s11
  rw [s00, s01, s10, s11]
  rw [trace_run2, trace_run2, trace_run2, trace_run2]
  unfold Dist
  have key : ∀ (x : I) (κ : Path seg) (q : Q),
      Complex.normSq (((Wop H (gflip g i) seg κ - Wop H g seg κ) *ᵥ X x) q) =
        ((Wop H g seg κ *ᵥ X x) q * star ((Wop H g seg κ *ᵥ X x) q) -
          (Wop H g seg κ *ᵥ X x) q * star ((Wop H (gflip g i) seg κ *ᵥ X x) q) -
          (Wop H (gflip g i) seg κ *ᵥ X x) q * star ((Wop H g seg κ *ᵥ X x) q) +
          (Wop H (gflip g i) seg κ *ᵥ X x) q * star ((Wop H (gflip g i) seg κ *ᵥ X x) q)).re := by
    intro x κ q
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    generalize (Wop H (gflip g i) seg κ *ᵥ X x) q = u
    generalize (Wop H g seg κ *ᵥ X x) q = v
    have e : Complex.normSq (u - v) = ((u - v) * star (u - v)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [e]
    congr 1
    rw [star_sub]
    ring
  simp_rw [key]
  simp only [← Complex.re_sum]
  have hq : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; ring
  rw [show (1 / 4 : ℝ) = ((1 / 4 : ℝ) : ℂ).re by simp, ← Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.ofReal_re, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  push_cast
  ring


/-! ### The capacity in kernel form -/

lemma hadAmp_sum_zero (R : OutReg M l 1) :
    (if R = (fun _ => 0) then (1 : ℂ) else 0) =
      (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ) * ∑ g, hadAmp g R := by
  set c : ℝ := (Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ with hc
  unfold hadAmp
  rw [← hc, ← Finset.mul_sum]
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  have hpi := Finset.prod_univ_sum (fun _ : Tup M l => (Finset.univ : Finset (Fin (2 ^ 1))))
    (fun t b => (-1 : ℂ) ^ (b.val * (R t).val))
  rw [Fintype.piFinset_univ] at hpi
  rw [← hpi]
  have hb : ∀ t, ∑ b : Fin (2 ^ 1), (-1 : ℂ) ^ (b.val * (R t).val) =
      if R t = 0 then 2 else 0 := by
    intro t
    rw [sum_fin2]
    simp only [Fin.val_zero, zero_mul, pow_zero, val_one_fin2, one_mul]
    rcases (by decide : ∀ a : Fin (2 ^ 1), a = 0 ∨ a = 1) (R t) with h | h
    · rw [h]; simp; norm_num
    · rw [h]; simp
  simp_rw [hb]
  have hc2 : (c : ℂ) * c = 1 / 2 ^ Fintype.card (Tup M l) := by
    have hr : c * c = 1 / (2 : ℝ) ^ Fintype.card (Tup M l) := by
      rw [hc, ← mul_inv, Real.mul_self_sqrt (by positivity), card_outReg]; ring
    rw [← Complex.ofReal_mul, hr]; push_cast; ring
  by_cases h0 : R = fun _ => 0
  · rw [if_pos h0]
    rw [Finset.prod_congr rfl (fun t _ => if_pos (by rw [h0]))]
    rw [Finset.prod_const, Finset.card_univ]
    have : (c : ℂ) * (c * 2 ^ Fintype.card (Tup M l)) = 1 := by
      rw [← mul_assoc, hc2]; field_simp
    simpa [mul_assoc] using this.symm
  · rw [if_neg h0]
    have : ∃ t, R t ≠ 0 := by
      by_contra hne
      push_neg at hne
      exact h0 (funext hne)
    obtain ⟨t, ht⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)]
    ring

lemma pair_sum (g : OutReg M l 1) (i : Tup M l) (f : OutReg M l 1 → ℂ) :
    ∑ g', f g' * (if (∀ j, j ≠ i → g j = g' j) then (1 / 2 : ℂ) * (-1 : ℂ) ^ ((g i).val + (g' i).val)
      else 0) = (1 / 2) * (f g - f (gflip g i)) := by
  have hne : g ≠ gflip g i := by
    intro h
    have := congrFun h i
    rw [gflip_self] at this
    exact (by decide : ∀ a : Fin (2 ^ 1), a ≠ bxor a 1) _ this
  rw [Finset.sum_eq_add g (gflip g i) hne]
  · have hp : ∀ k : ℕ, (-1 : ℂ) ^ (k + k) = 1 := fun k => by rw [← two_mul, pow_mul]; norm_num
    rw [if_pos (fun j _ => rfl), if_pos (fun j hj => (gflip_ne g i j hj).symm), hp, gflip_self,
      flip_par]
    ring
  · intro g' _ hg'
    rw [if_neg, mul_zero]
    intro hall
    rcases (by decide : ∀ a b : Fin (2 ^ 1), b = a ∨ b = bxor a 1) (g i) (g' i) with h | h
    · apply hg'.1
      funext j
      by_cases hj : j = i
      · subst hj; exact h
      · exact (hall j hj).symm
    · apply hg'.2
      funext j
      by_cases hj : j = i
      · subst hj; rw [gflip_self]; exact h
      · rw [gflip_ne _ _ _ hj]; exact (hall j hj).symm
  · simp
  · simp


lemma initQR_eq (q0 : Q) :
    initQR (M := M) (l := l) (k := 1) q0 =
      ∑ g : OutReg M l 1, ∑ g' : OutReg M l 1,
        ((((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ)) •
          Matrix.kronecker (∑ _x : Unit, outer (ket q0) (ket q0)) (outer (hadAmp g) (hadAmp g')) := by
  set c : ℂ := (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ) with hc
  ext ⟨w, R⟩ ⟨w', R'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker,
    kroneckerMap_apply, Fintype.sum_unique, outer, of_apply]
  unfold initQR proj ket
  simp only [of_apply, Prod.mk.injEq]
  have hR : (if w = q0 ∧ R = (fun _ => (0 : Fin (2 ^ 1))) then (1 : ℂ) else 0) =
      (if w = q0 then 1 else 0) * (if R = fun _ => 0 then 1 else 0) := by
    by_cases a : w = q0 <;> by_cases b : R = (fun _ => (0 : Fin (2 ^ 1))) <;> simp [a, b]
  have hR' : (if w' = q0 ∧ R' = (fun _ => (0 : Fin (2 ^ 1))) then (1 : ℂ) else 0) =
      (if w' = q0 then 1 else 0) * (if R' = fun _ => 0 then 1 else 0) := by
    by_cases a : w' = q0 <;> by_cases b : R' = (fun _ => (0 : Fin (2 ^ 1))) <;> simp [a, b]
  rw [hR, hR']
  have h1 := hadAmp_sum_zero (M := M) (l := l) R
  have h2 := hadAmp_sum_zero (M := M) (l := l) R'
  rw [← hc] at h1 h2
  rw [h1, h2]
  have hcs : star c = c := by rw [hc, Complex.star_def, Complex.conj_ofReal]
  rw [star_mul', star_mul', hcs, star_sum, Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
  ring

/-- The two-sided kernel `T(u, v) = ∑ ⟨W_v X, W_u X⟩`. -/
noncomputable def Tk (H : Fin M → Fin (2 ^ n)) (u v : Tup M l → Fin (2 ^ 1))
    (prog : List (QStep Q M l n 1)) {I : Type} [Fintype I] (X : I → Q → ℂ) : ℂ :=
  ∑ x, ∑ κ : Path prog, ∑ q, (Wop H u prog κ *ᵥ X x) q * star ((Wop H v prog κ *ᵥ X x) q)

lemma Dist_eq_T (H : Fin M → Fin (2 ^ n)) (a b : Tup M l → Fin (2 ^ 1))
    (prog : List (QStep Q M l n 1)) {I : Type} [Fintype I] (X : I → Q → ℂ) :
    Dist H a b prog X = (Tk H b b prog X - Tk H b a prog X - Tk H a b prog X +
      Tk H a a prog X).re := by
  unfold Dist Tk
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.sub_mulVec, Pi.sub_apply]
  generalize (Wop H a prog κ *ᵥ X x) q = u
  generalize (Wop H b prog κ *ᵥ X x) q = v
  have e : Complex.normSq (u - v) = ((u - v) * star (u - v)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [e]
  congr 1
  rw [star_sub]
  ring

lemma diag_sum2 {α β J : Type} [Fintype α] [Fintype β] (s : Finset J) (c : ℂ)
    (K : α → β → Matrix J J ℂ) :
    ∑ z ∈ s, (∑ a, ∑ b, c • K a b) z z = ∑ a, ∑ b, c * ∑ z ∈ s, K a b z z := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

/-- The flip of entry `i` as an involution of oracles. -/
def gflipEq (i : Tup M l) : OutReg M l 1 ≃ OutReg M l 1 where
  toFun g := gflip g i
  invFun g := gflip g i
  left_inv g := gflip_gflip g i
  right_inv g := gflip_gflip g i

lemma cap_contrib (H : Fin M → Fin (2 ^ n)) (q0 : Q) (prog : List (QStep Q M l n 1))
    (i : Tup M l) :
    (∑ z ∈ Finset.univ.filter (fun z : Q × OutReg M l 1 => (z.2 i).val ≠ 0),
        (runWrite H prog (initQR q0) z z).re) =
      (Fintype.card (OutReg M l 1) : ℝ)⁻¹ *
        ∑ g, (1 / 4) * Dist H (gflip g i) g prog (fun _ : Unit => ket q0) := by
  rw [initQR_eq, runWrite_sum]
  simp_rw [runWrite_sum, runWrite_smul, runWrite_had]
  rw [← Complex.re_sum, diag_sum2]
  simp_rw [meas_kron, hadSum]
  have hT : ∀ g g' : OutReg M l 1,
      trace (run2 H g g' prog (∑ _x : Unit, outer (ket q0) (ket q0))) =
        Tk H g g' prog (fun _ : Unit => ket q0) := fun g g' =>
    trace_run2 H g g' prog (fun _ : Unit => ket q0)
  simp_rw [hT]
  set CC : ℂ := (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ) *
    (((Real.sqrt (Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) : ℂ) with hCC
  have hp : ∀ g : OutReg M l 1, ∑ g', CC * (Tk H g g' prog (fun _ : Unit => ket q0) *
      (if (∀ j, j ≠ i → g j = g' j) then (1 / 2 : ℂ) * (-1 : ℂ) ^ ((g i).val + (g' i).val)
        else 0)) = CC * ((1 / 2) * (Tk H g g prog (fun _ : Unit => ket q0) -
          Tk H g (gflip g i) prog (fun _ : Unit => ket q0))) := by
    intro g
    rw [← Finset.mul_sum, pair_sum g i (fun g' => Tk H g g' prog (fun _ : Unit => ket q0))]
  simp_rw [hp]
  have hcc : CC = (((Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) := by
    rw [hCC, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  set A := ∑ g, Tk H g g prog (fun _ : Unit => ket q0) with hA
  set Bs := ∑ g, Tk H g (gflip g i) prog (fun _ : Unit => ket q0) with hBs
  have r1 : ∑ g : OutReg M l 1, Tk H (gflip g i) (gflip g i) prog (fun _ : Unit => ket q0) = A :=
    Fintype.sum_equiv (gflipEq i) _ _ (fun g => rfl)
  have r2 : ∑ g : OutReg M l 1, Tk H (gflip g i) g prog (fun _ : Unit => ket q0) = Bs := by
    refine Fintype.sum_equiv (gflipEq i) _ _ (fun g => ?_)
    show _ = Tk H (gflip g i) (gflip (gflip g i) i) prog _
    rw [gflip_gflip]
  have hR : ∑ g, (1 / 4 : ℝ) * Dist H (gflip g i) g prog (fun _ : Unit => ket q0) =
      (1 / 4) * (2 * (A - Bs)).re := by
    simp_rw [Dist_eq_T]
    rw [← Finset.mul_sum, ← Complex.re_sum]
    congr 2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [r1, r2]
    ring
  have hL : ∑ g, CC * ((1 / 2) * (Tk H g g prog (fun _ : Unit => ket q0) -
      Tk H g (gflip g i) prog (fun _ : Unit => ket q0))) =
      (((Fintype.card (OutReg M l 1) : ℝ))⁻¹ : ℝ) * ((1 / 2) * (A - Bs)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hcc]
  rw [hL, hR, Complex.re_ofReal_mul]
  congr 1
  have : (1 / 2 : ℂ) * (A - Bs) = ((1 / 4 : ℝ) : ℂ) * (2 * (A - Bs)) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]


/-! ### Assembly helpers -/

lemma sliceAdvice_eq (H : Fin M → Fin (2 ^ n)) (g : OutReg M l 1) (q0 : Q) {L : ℕ}
    (segs : Fin L → List (QStep Q M l n 1)) (t : Fin L) :
    sliceAdvice q0 segs t H g = ∑ x, outer (advVec H g q0 segs t.val x) (advVec H g q0 segs t.val x) := by
  unfold sliceAdvice
  rw [runPhase_eq_run2]
  show run2 H g g (pre segs t.val) (proj (ket q0)) = _
  have hre : ∑ x : Unit × Path (pre segs t.val),
      outer (advVec H g q0 segs t.val x) (advVec H g q0 segs t.val x) =
      ∑ κ : Path (pre segs t.val), outer (Wop H g (pre segs t.val) κ *ᵥ ket q0)
        (Wop H g (pre segs t.val) κ *ᵥ ket q0) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    rfl
  rw [hre, run2_eq]
  refine Finset.sum_congr rfl fun κ _ => ?_
  exact W_outer _ _ _ _

lemma Ft_eq (H : Fin M → Fin (2 ^ n)) (g : OutReg M l 1) (i : Tup M l) (q0 : Q) {L : ℕ}
    (segs : Fin L → List (QStep Q M l n 1)) (t : Fin L) :
    (∑ z ∈ Finset.univ.filter (fun z : Q × OutReg M l 1 => (z.2 i).val ≠ 0),
        (runWrite H (segs t) (Matrix.kronecker (sliceAdvice q0 segs t H g) (proj (ghatMinus g i)))
          z z).re) = (1 / 4) * Dist H (gflip g i) g (segs t) (advVec H g q0 segs t.val) := by
  rw [sliceAdvice_eq]
  exact flip_prob H g i (segs t) (advVec H g q0 segs t.val)

lemma P_bound (H : Fin M → Fin (2 ^ n)) (g0 g1 : OutReg M l 1) (q0 : Q) {L : ℕ}
    (segs : Fin L → List (QStep Q M l n 1)) :
    Dist H g0 g1 (pre segs L) (fun _ : Unit => ket q0) ≤
      L * ∑ t : Fin L, Dist H g0 g1 (segs t) (advVec H g1 q0 segs t.val) := by
  have h := slices_bound H g0 g1 q0 segs L le_rfl
  have hs : ∑ t ∈ Finset.range L, (if h : t < L then
      Real.sqrt (Dist H g0 g1 (segs ⟨t, h⟩) (advVec H g1 q0 segs t)) else 0) =
      ∑ t : Fin L, Real.sqrt (Dist H g0 g1 (segs t) (advVec H g1 q0 segs t.val)) := by
    rw [Finset.sum_range (fun t => if h : t < L then
      Real.sqrt (Dist H g0 g1 (segs ⟨t, h⟩) (advVec H g1 q0 segs t)) else 0)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [dif_pos t.isLt]
  rw [hs] at h
  have h0 : 0 ≤ Real.sqrt (Dist H g0 g1 (pre segs L) (fun _ : Unit => ket q0)) := Real.sqrt_nonneg _
  have hsq := pow_le_pow_left₀ h0 h 2
  rw [Real.sq_sqrt (Dist_nonneg _ _ _ _ _)] at hsq
  refine le_trans hsq ?_
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L)))
    (f := fun t => Real.sqrt (Dist H g0 g1 (segs t) (advVec H g1 q0 segs t.val)))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  refine le_trans this (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Real.sq_sqrt (Dist_nonneg _ _ _ _ _)]

end L96

open Matrix in
theorem solution {M l n : ℕ} (yH : (Fin M → Fin (2 ^ n)) → Fin (2 ^ n))
    (B : USpaceAlg M l n 1) (L : ℕ) (segs : Fin L → List (QStep B.Q M l n 1))
    (hslice : IsSlicing B.prog segs) (pe : ℝ)
    (hflip : ∀ t : Fin L, PeBoundedFlipping (segs t) (sliceAdvice B.q0 segs t) pe) :
    capacity yH B.q0 B.prog ≤ (L : ℝ) ^ 2 * (M : ℝ) ^ l * pe := by
  set cH : ℝ := (Fintype.card (Fin M → Fin (2 ^ n)) : ℝ) with hcH
  set cO : ℝ := (Fintype.card (OutReg M l 1) : ℝ) with hcO
  set cT : ℝ := (Fintype.card (Tup M l) : ℝ) with hcT
  have hcH0 : 0 < cH := by
    have : 0 < Fintype.card (Fin M → Fin (2 ^ n)) := Fintype.card_pos
    rw [hcH]; exact_mod_cast this
  have hcO0 : 0 < cO := by
    have : 0 < Fintype.card (OutReg M l 1) := Fintype.card_pos
    rw [hcO]; exact_mod_cast this
  have hcT0 : 0 ≤ cT := Nat.cast_nonneg _
  have hprog : B.prog = L96.pre segs L := by
    rw [hslice]; unfold L96.pre; rw [List.take_of_length_le (by simp)]
  let F : Fin L → (Fin M → Fin (2 ^ n)) → OutReg M l 1 → Tup M l → ℝ := fun t H g i =>
    ∑ z ∈ Finset.univ.filter (fun z : B.Q × OutReg M l 1 => (z.2 i).val ≠ 0),
      (runWrite H (segs t) (Matrix.kronecker (sliceAdvice B.q0 segs t H g)
        (proj (ghatMinus g i))) z z).re
  -- the capacity as a sum over tuples
  have hcap : capacity yH B.q0 B.prog = cH⁻¹ * ∑ H, ∑ i, (if InYH yH H i then
      ∑ z ∈ Finset.univ.filter (fun z : B.Q × OutReg M l 1 => (z.2 i).val ≠ 0),
        (runWrite H B.prog (initQR B.q0) z z).re else 0) := by
    unfold capacity avg
    congr 1
    refine Finset.sum_congr rfl fun H _ => ?_
    unfold capCount
    simp_rw [Finset.card_filter]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : InYH yH H i
    · rw [if_pos hi, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : (z.2 i).val ≠ 0
      · rw [if_pos ⟨hi, hz⟩, if_pos hz, mul_one]
      · rw [if_neg (fun h => hz h.2), if_neg hz, mul_zero]
    · rw [if_neg hi]
      exact Finset.sum_eq_zero fun z _ => by rw [if_neg (fun h => hi h.1), mul_zero]
  -- per-tuple bound
  have hP : ∀ H i, (∑ z ∈ Finset.univ.filter (fun z : B.Q × OutReg M l 1 => (z.2 i).val ≠ 0),
      (runWrite H B.prog (initQR B.q0) z z).re) ≤
      cO⁻¹ * ∑ g, ∑ t : Fin L, (L : ℝ) * F t H g i := by
    intro H i
    rw [L96.cap_contrib, hprog]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcO0.le)
    refine Finset.sum_le_sum fun g _ => ?_
    have hb := L96.P_bound H (L96.gflip g i) g B.q0 segs
    have hF : ∀ t : Fin L, F t H g i =
        (1 / 4) * L96.Dist H (L96.gflip g i) g (segs t) (L96.advVec H g B.q0 segs t.val) :=
      fun t => L96.Ft_eq H g i B.q0 segs t
    simp_rw [hF]
    rw [← Finset.mul_sum]
    have : ∑ t : Fin L, (1 / 4 : ℝ) * L96.Dist H (L96.gflip g i) g (segs t)
        (L96.advVec H g B.q0 segs t.val) = (1 / 4) * ∑ t : Fin L,
          L96.Dist H (L96.gflip g i) g (segs t) (L96.advVec H g B.q0 segs t.val) := by
      rw [Finset.mul_sum]
    rw [this]
    nlinarith
  -- flip test averages
  let G : Fin L → (Fin M → Fin (2 ^ n)) → OutReg M l 1 → Tup M l → ℝ := fun t H g i =>
    if InYH yH H i then F t H g i else 0
  have hA : ∀ t : Fin L, avgFlipTest yH (segs t) (sliceAdvice B.q0 segs t) =
      (cH * cO)⁻¹ * (cT⁻¹ * ∑ H, ∑ g, ∑ i, G t H g i) := by
    intro t
    unfold avgFlipTest avg
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
    congr 1
    unfold flipTest
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.mul_sum]
    rfl
  have hA' : ∀ t : Fin L, ∑ H, ∑ g, ∑ i, G t H g i ≤ cH * cO * cT * pe := by
    intro t
    by_cases hT0 : cT = 0
    · have hempty : IsEmpty (Tup M l) := by
        rw [hcT] at hT0
        have : Fintype.card (Tup M l) = 0 := by exact_mod_cast hT0
        exact Fintype.card_eq_zero_iff.mp this
      have : ∀ H g, ∑ i, G t H g i = 0 := fun H g => Finset.sum_of_isEmpty _
      simp_rw [this, Finset.sum_const_zero]
      rw [hT0]; simp
    · have h1 := hflip t yH
      rw [hA t] at h1
      have hpos : 0 < cH * cO * cT := by
        have : 0 < cT := lt_of_le_of_ne hcT0 (Ne.symm hT0)
        positivity
      have e : ∑ H, ∑ g, ∑ i, G t H g i =
          cH * cO * cT * ((cH * cO)⁻¹ * (cT⁻¹ * ∑ H, ∑ g, ∑ i, G t H g i)) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 hpos.le
  -- assemble
  rw [hcap]
  have step1 : ∑ H, ∑ i, (if InYH yH H i then
      ∑ z ∈ Finset.univ.filter (fun z : B.Q × OutReg M l 1 => (z.2 i).val ≠ 0),
        (runWrite H B.prog (initQR B.q0) z z).re else 0) ≤
      ∑ H, ∑ i, cO⁻¹ * ∑ g, ∑ t : Fin L, (L : ℝ) * G t H g i := by
    refine Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun i _ => ?_
    by_cases hi : InYH yH H i
    · rw [if_pos hi]
      refine le_trans (hP H i) (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun t _ => ?_
      simp only [G, if_pos hi]
    · rw [if_neg hi]
      have : ∀ g t, G t H g i = 0 := fun g t => by simp only [G, if_neg hi]
      simp [this]
  have step2 : ∑ H, ∑ i, cO⁻¹ * ∑ g, ∑ t : Fin L, (L : ℝ) * G t H g i =
      cO⁻¹ * L * ∑ t : Fin L, ∑ H, ∑ g, ∑ i, G t H g i := by
    have e : ∀ t H g i, cO⁻¹ * L * G t H g i = cO⁻¹ * ((L : ℝ) * G t H g i) :=
      fun _ _ _ _ => by ring
    simp only [Finset.mul_sum, e]
    calc ∑ H, ∑ i, ∑ g, ∑ t : Fin L, cO⁻¹ * ((L : ℝ) * G t H g i)
        = ∑ H, ∑ g, ∑ i, ∑ t : Fin L, cO⁻¹ * ((L : ℝ) * G t H g i) :=
          Finset.sum_congr rfl fun H _ => Finset.sum_comm
      _ = ∑ H, ∑ g, ∑ t : Fin L, ∑ i, cO⁻¹ * ((L : ℝ) * G t H g i) :=
          Finset.sum_congr rfl fun H _ => Finset.sum_congr rfl fun g _ => Finset.sum_comm
      _ = ∑ H, ∑ t : Fin L, ∑ g, ∑ i, cO⁻¹ * ((L : ℝ) * G t H g i) :=
          Finset.sum_congr rfl fun H _ => Finset.sum_comm
      _ = ∑ t : Fin L, ∑ H, ∑ g, ∑ i, cO⁻¹ * ((L : ℝ) * G t H g i) := Finset.sum_comm
  have hcTM : cT = (M : ℝ) ^ l := by
    rw [hcT, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  calc cH⁻¹ * ∑ H, ∑ i, (if InYH yH H i then
        ∑ z ∈ Finset.univ.filter (fun z : B.Q × OutReg M l 1 => (z.2 i).val ≠ 0),
          (runWrite H B.prog (initQR B.q0) z z).re else 0)
      ≤ cH⁻¹ * ∑ H, ∑ i, cO⁻¹ * ∑ g, ∑ t : Fin L, (L : ℝ) * G t H g i :=
        mul_le_mul_of_nonneg_left step1 (inv_nonneg.mpr hcH0.le)
    _ = cH⁻¹ * (cO⁻¹ * L * ∑ t : Fin L, ∑ H, ∑ g, ∑ i, G t H g i) := by rw [step2]
    _ ≤ cH⁻¹ * (cO⁻¹ * L * ∑ t : Fin L, cH * cO * cT * pe) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcH0.le)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun t _ => hA' t
    _ = (L : ℝ) ^ 2 * (M : ℝ) ^ l * pe := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hcTM]
        field_simp
