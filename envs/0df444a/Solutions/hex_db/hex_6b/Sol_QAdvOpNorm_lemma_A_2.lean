-- Prove2me | solution 1 for QAdvOpNorm.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:04:25.280488+00:00
-- url     : https://prove2.me/submissions/3d2faac2-1503-4c72-a13e-c756aad41dea

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game
import Theorems.hex_34.hex_d2.Thm_QAdvOpNorm_fact_2_2
import Theorems.hex_6b.hex_9c.Thm_QAdvOpNorm_fact_2_4
import Theorems.hex_7d.hex_fa.Thm_QAdvOpNorm_theorem_3_3

set_option autoImplicit false

open Matrix WithLp
open scoped ComplexOrder

open QAdvOpNorm

namespace CX

/-- slice-wise membership in `L_P ⊗ H_Z` -/
def InL (Ω : BaseModel) (P : ℕ) {Z : Type} (v : Ω.space.F × Z → ℂ) : Prop :=
  ∀ z, (toLp 2 fun H => v (H, z)) ∈ Ω.L P

lemma projMat_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (w : ι → ℂ) :
    projMat K *ᵥ w = ofLp (K.starProjection (toLp 2 w)) := by
  have h := ofLp_toEuclideanCLM (𝕜 := ℂ) (projMat K) (toLp 2 w)
  rw [ofLp_toLp] at h
  rw [← h]
  simp [projMat]

lemma tensorId_mulVec_apply {ι Z : Type} [Fintype ι] [Fintype Z] [DecidableEq Z]
    (X : Matrix ι ι ℂ) (v : ι × Z → ℂ) (p : ι × Z) :
    (tensorId Z X *ᵥ v) p = (X *ᵥ fun i => v (i, p.2)) p.1 := by
  simp only [tensorId, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma inL_iff (Ω : BaseModel) (P : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z]
    (v : Ω.space.F × Z → ℂ) :
    tensorId Z (Ω.projLe P) *ᵥ v = v ↔ InL Ω P v := by
  constructor
  · intro h z
    have hz : Ω.projLe P *ᵥ (fun H => v (H, z)) = fun H => v (H, z) := by
      funext H
      have := congrFun h (H, z)
      rw [tensorId_mulVec_apply] at this
      exact this
    rw [BaseModel.projLe, projMat_mulVec] at hz
    rw [← Submodule.starProjection_eq_self_iff]
    apply_fun toLp 2 at hz
    simpa using hz
  · intro h
    funext p
    rw [tensorId_mulVec_apply, BaseModel.projLe, projMat_mulVec,
      Submodule.starProjection_eq_self_iff.mpr (h p.2)]

lemma L_mono (Ω : BaseModel) {P Q : ℕ} (h : P ≤ Q) : Ω.L P ≤ Ω.L Q := by
  cases Ω with
  | qrom N M hN hM =>
    show funL N M P ≤ funL N M Q
    apply Submodule.span_mono
    rintro _ ⟨D, rfl⟩
    exact ⟨⟨D.1, le_trans D.2 h⟩, rfl⟩
  | qrpm N hN =>
    show permL N P ≤ permL N Q
    apply Submodule.span_mono
    rintro _ ⟨α, rfl⟩
    exact ⟨⟨α.1, α.2.1, le_trans α.2.2 h⟩, rfl⟩

lemma InL.mono {Ω : BaseModel} {P Q : ℕ} {Z : Type} {v : Ω.space.F × Z → ℂ}
    (hv : InL Ω P v) (h : P ≤ Q) : InL Ω Q v := fun z => L_mono Ω h (hv z)

/-- action of an oracle-controlled family `Σ_H |H⟩⟨H| ⊗ X^H` -/
def act {F Z1 Z2 : Type} [Fintype Z2] (X : F → Matrix Z1 Z2 ℂ) (v : F × Z2 → ℂ) :
    F × Z1 → ℂ :=
  fun p => ∑ z, X p.1 p.2 z * v (p.1, z)

/-- the family raises the database size by at most `k` -/
def Raise (Ω : BaseModel) (k : ℕ) {Z1 Z2 : Type} [Fintype Z2]
    (X : Ω.space.F → Matrix Z1 Z2 ℂ) : Prop :=
  ∀ P (v : Ω.space.F × Z2 → ℂ), InL Ω P v → InL Ω (P + k) (act X v)

lemma Raise.mono {Ω : BaseModel} {k k' : ℕ} {Z1 Z2 : Type} [Fintype Z2]
    {X : Ω.space.F → Matrix Z1 Z2 ℂ} (hX : Raise Ω k X) (h : k ≤ k') : Raise Ω k' X :=
  fun P v hv => (hX P v hv).mono (by omega)

lemma act_mul {F Z1 Z2 Z3 : Type} [Fintype Z2] [Fintype Z3]
    (X : F → Matrix Z1 Z2 ℂ) (Y : F → Matrix Z2 Z3 ℂ) (v : F × Z3 → ℂ) :
    act (fun H => X H * Y H) v = act X (act Y v) := by
  funext p
  simp only [act, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr rfl; intro y _; ring

lemma Raise.mul {Ω : BaseModel} {a b : ℕ} {Z1 Z2 Z3 : Type} [Fintype Z2] [Fintype Z3]
    {X : Ω.space.F → Matrix Z1 Z2 ℂ} {Y : Ω.space.F → Matrix Z2 Z3 ℂ}
    (hX : Raise Ω a X) (hY : Raise Ω b Y) : Raise Ω (a + b) (fun H => X H * Y H) := by
  intro P v hv
  rw [act_mul]
  have := hX _ _ (hY P v hv)
  rwa [show P + b + a = P + (a + b) by omega] at this

lemma toLp_sum_smul {F Z : Type} [Fintype F] [Fintype Z] (c : Z → ℂ) (f : Z → F → ℂ) :
    (toLp 2 (fun H => ∑ z, c z * f z H) : EuclideanSpace ℂ F) =
      ∑ z, c z • (toLp 2 (f z) : EuclideanSpace ℂ F) := by
  ext H
  simp [Finset.sum_apply]

lemma inL_sum_smul {Ω : BaseModel} {P : ℕ} {Z1 Z2 : Type} [Fintype Z2]
    (c : Z1 → Z2 → ℂ) (v : Ω.space.F × Z2 → ℂ) (hv : InL Ω P v) :
    InL Ω P (fun p : Ω.space.F × Z1 => ∑ z, c p.2 z * v (p.1, z)) := by
  intro z1
  rw [toLp_sum_smul (fun z => c z1 z) (fun z H => v (H, z))]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hv z)

lemma inL_lin {Ω : BaseModel} {P : ℕ} {Z : Type} (c d : ℂ) (v w : Ω.space.F × Z → ℂ)
    (hv : InL Ω P v) (hw : InL Ω P w) : InL Ω P (fun p => c * v p + d * w p) := by
  intro z
  have : (toLp 2 fun H => c * v (H, z) + d * w (H, z) : EuclideanSpace ℂ Ω.space.F) =
      c • (toLp 2 fun H => v (H, z)) + d • (toLp 2 fun H => w (H, z)) := by
    ext H; simp
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hv z)) (Submodule.smul_mem _ _ (hw z))

lemma Raise.const {Ω : BaseModel} {Z1 Z2 : Type} [Fintype Z2] (U : Matrix Z1 Z2 ℂ) :
    Raise Ω 0 (fun _ => U) := by
  intro P v hv
  exact inL_sum_smul (fun z1 z2 => U z1 z2) v hv

lemma act_phaseOp {Ω : OracleSpace} {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ω.X × Fin Ω.m) (v : Ω.F × Z → ℂ) :
    act (fun H => Ω.phaseOp q H) v = Ω.purPhaseOp q *ᵥ v := by
  funext p
  rw [OracleSpace.purPhaseOp, mulVec_diagonal]
  simp [act, OracleSpace.phaseOp, diagonal_apply]

lemma Raise.phase (Ω : BaseModel) {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ω.space.X × Fin Ω.space.m) : Raise Ω 1 (fun H => Ω.space.phaseOp q H) := by
  intro P v hv
  rw [act_phaseOp]
  rw [← inL_iff] at hv ⊢
  cases Ω with
  | qrom N M hN hM => exact fact_2_2 N M hN hM Z q P v hv
  | qrpm N hN => exact fact_2_4 N hN Z q P v hv

lemma omega_star (m k k' : ℕ) (h : m ∣ k + k') : star (omega m k) = omega m k' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [omega]
  obtain ⟨c, hc⟩ := h
  have hk' : (k' : ℂ) = m * c - k := by
    have : ((k + k' : ℕ) : ℂ) = ((m * c : ℕ) : ℂ) := by rw [hc]
    push_cast at this; linear_combination this
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold omega
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj, hk']
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (↑m * ↑c - ↑k) / ↑m =
      (c : ℂ) * (2 * Real.pi * Complex.I) + (-(2 * Real.pi * Complex.I * k / m)) by
    field_simp; ring]
  rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
  ring

lemma phase_star (Ω : OracleSpace) (H : Ω.F) (x : Ω.X) (u : Fin Ω.m) :
    star (Ω.phase H (x, u)) = Ω.phase H (x, -u) := by
  unfold OracleSpace.phase
  apply omega_star
  have h2 : Ω.m ∣ (-u : Fin Ω.m).val + u.val := by
    rw [Fin.val_neg' u]
    have hu := u.2
    rcases Nat.eq_zero_or_pos u.val with h0 | hpos
    · rw [h0, Nat.sub_zero, Nat.mod_self]; simp
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨1, by omega⟩
  simp only
  rw [← add_mul, add_comm]
  exact Dvd.dvd.mul_right h2 _

lemma phaseOp_conjTranspose {Ω : OracleSpace} {Z : Type} [DecidableEq Z]
    (q : Z → Ω.X × Fin Ω.m) (H : Ω.F) :
    (Ω.phaseOp q H)ᴴ = Ω.phaseOp (fun z => ((q z).1, -(q z).2)) H := by
  unfold OracleSpace.phaseOp
  rw [diagonal_conjTranspose]
  congr 1
  funext z
  simp only [Pi.star_apply]
  rw [show q z = ((q z).1, (q z).2) from rfl, phase_star]

lemma Raise.phase_adj (Ω : BaseModel) {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ω.space.X × Fin Ω.space.m) :
    Raise Ω 1 (fun H => (Ω.space.phaseOp q H)ᴴ) := by
  have : (fun H => (Ω.space.phaseOp q H)ᴴ) =
      fun H => Ω.space.phaseOp (fun z => ((q z).1, -(q z).2)) H := by
    funext H; exact phaseOp_conjTranspose q H
  rw [this]
  exact Raise.phase Ω _

/-- the family and its adjoint family both raise the size by at most `k` -/
def Good (Ω : BaseModel) (k : ℕ) {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    (X : Ω.space.F → Matrix Z1 Z2 ℂ) : Prop :=
  Raise Ω k X ∧ Raise Ω k (fun H => (X H)ᴴ)

lemma Good.mono {Ω : BaseModel} {k k' : ℕ} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    {X : Ω.space.F → Matrix Z1 Z2 ℂ} (hX : Good Ω k X) (h : k ≤ k') : Good Ω k' X :=
  ⟨hX.1.mono h, hX.2.mono h⟩

lemma Good.mul {Ω : BaseModel} {a b : ℕ} {Z1 Z2 Z3 : Type} [Fintype Z1] [Fintype Z2]
    [Fintype Z3] {X : Ω.space.F → Matrix Z1 Z2 ℂ} {Y : Ω.space.F → Matrix Z2 Z3 ℂ}
    (hX : Good Ω a X) (hY : Good Ω b Y) : Good Ω (a + b) (fun H => X H * Y H) := by
  refine ⟨hX.1.mul hY.1, ?_⟩
  have := hY.2.mul hX.2
  simp only [conjTranspose_mul]
  exact this.mono (by omega)

lemma Good.adj {Ω : BaseModel} {k : ℕ} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    {X : Ω.space.F → Matrix Z1 Z2 ℂ} (hX : Good Ω k X) : Good Ω k (fun H => (X H)ᴴ) := by
  refine ⟨hX.2, ?_⟩
  simp only [conjTranspose_conjTranspose]
  exact hX.1

lemma Good.const {Ω : BaseModel} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    (U : Matrix Z1 Z2 ℂ) : Good Ω 0 (fun _ => U) := ⟨Raise.const U, Raise.const Uᴴ⟩

lemma Good.phase (Ω : BaseModel) {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ω.space.X × Fin Ω.space.m) : Good Ω 1 (fun H => Ω.space.phaseOp q H) :=
  ⟨Raise.phase Ω q, Raise.phase_adj Ω q⟩

lemma good_runTo (Ω : BaseModel) {Z : Type} [Fintype Z] [DecidableEq Z] {t : ℕ}
    (c : QCirc Ω.space Z t) (k : ℕ) : Good Ω k (fun H => c.runTo H k) := by
  induction k with
  | zero => exact Good.const (c.U 0)
  | succ k ih =>
    have := ((Good.const (Ω := Ω) (c.U (k+1))).mul (Good.phase Ω (c.q k))).mul ih
    exact this.mono (by omega)

section Lifts

variable {Ω : BaseModel} (G : Game Ω.space) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
  (alg : OnlineAlg G.Pub T A)

/-- block-diagonal operator in the `A ⊗ W` registers -/
def blk (B : A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) :
    Matrix (Full G alg) (Full G alg) ℂ :=
  fun r c => if r.1 = c.1 ∧ r.2.1 = c.2.1 then B (r.1, r.2.1) r.2.2 c.2.2 else 0

omit [Fintype A] in
lemma blk_conjTranspose (B : A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) :
    (blk G alg B)ᴴ = blk G alg (fun aw => (B aw)ᴴ) := by
  ext ⟨a, w, x⟩ ⟨a', w', x'⟩
  simp only [conjTranspose_apply, blk]
  by_cases h : a = a' ∧ w = w'
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), star_zero]

lemma act_blk (B : Ω.space.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (v : Ω.space.F × Full G alg → ℂ) (H : Ω.space.F) (a : A) (w : alg.W) (cp : G.C × G.Pub) :
    act (fun H => blk G alg (B H)) v (H, (a, w, cp)) =
      act (fun H => B H (a, w)) (fun q : Ω.space.F × (G.C × G.Pub) => v (q.1, (a, w, q.2)))
        (H, cp) := by
  show ∑ z : A × (alg.W × (G.C × G.Pub)), blk G alg (B H) (a, w, cp) z * v (H, z) =
    ∑ z, B H (a, w) cp z * v (H, (a, w, z))
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp [blk]
    · intro w' _ hw
      apply Finset.sum_eq_zero
      intro y _
      simp [blk, Ne.symm hw]
    · simp
  · intro a' _ ha
    apply Finset.sum_eq_zero
    intro y _
    simp [blk, Ne.symm ha]
  · simp

lemma raise_blk {k : ℕ} (B : Ω.space.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (hB : ∀ aw, Raise Ω k (fun H => B H aw)) : Raise Ω k (fun H => blk G alg (B H)) := by
  intro P v hv z
  obtain ⟨a, w, cp⟩ := z
  have hsub : InL Ω P (fun q : Ω.space.F × (G.C × G.Pub) => v (q.1, (a, w, q.2))) :=
    fun cp => hv (a, w, cp)
  have := hB (a, w) P _ hsub cp
  simpa only [act_blk] using this

lemma good_blk {k : ℕ} (B : Ω.space.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (hB : ∀ aw, Good Ω k (fun H => B H aw)) : Good Ω k (fun H => blk G alg (B H)) := by
  refine ⟨raise_blk G alg B (fun aw => (hB aw).1), ?_⟩
  simp only [blk_conjTranspose]
  exact raise_blk G alg (fun H aw => (B H aw)ᴴ) (fun aw => (hB aw).2)

omit [Fintype A] in
lemma liftG_eq_blk (X : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) :
    liftG G alg X = blk G alg (fun _ => X) := rfl

omit [Fintype A] in
lemma liftCtrl_eq_blk (X : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ) (b : A × alg.W → Bool) :
    liftCtrl G alg X b = blk G alg (fun aw => if b aw then X else 1) := by
  ext r c
  simp only [liftCtrl, blk]
  by_cases h : r.1 = c.1 ∧ r.2.1 = c.2.1
  · rw [if_pos h, if_pos h]
    by_cases hb : b (r.1, r.2.1) = true
    · simp [hb]
    · simp [hb, one_apply]
  · rw [if_neg h, if_neg h]

lemma good_liftG {k : ℕ} {X : Ω.space.F → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (hX : Good Ω k X) : Good Ω k (fun H => QAdvOpNorm.liftG G alg (X H)) :=
  good_blk G alg (fun H _ => X H) (fun _ => hX)

lemma good_liftCtrl {k : ℕ} {X : Ω.space.F → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (hX : Good Ω k X) (b : A × alg.W → Bool) :
    Good Ω k (fun H => QAdvOpNorm.liftCtrl G alg (X H) b) := by
  simp only [liftCtrl_eq_blk]
  refine good_blk G alg (fun H aw => if b aw then X H else 1) (fun aw => ?_)
  by_cases hb : b aw = true
  · simp only [hb, if_true]; exact hX
  · simp only [hb]; exact (Good.const (Ω := Ω) (1 : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)).mono
      (Nat.zero_le _)

lemma good_advRunTo (k : ℕ) : Good Ω k (fun H => QAdvOpNorm.advRunTo G alg H k) := by
  induction k with
  | zero => exact Good.const _
  | succ k ih =>
    have h1 : Good Ω 1 (fun H => QAdvOpNorm.liftCtrl G alg (G.iface.run H) (alg.ctrl k)) :=
      good_liftCtrl G alg (good_runTo Ω G.iface 1) (alg.ctrl k)
    have := ((Good.const (Ω := Ω) (liftA G alg (alg.U (k+1)))).mul h1).mul ih
    exact this.mono (by omega)

lemma good_jointU : Good Ω (G.TV + alg.t + G.TS) (fun H => QAdvOpNorm.jointU G alg H) := by
  have h1 : Good Ω G.TV (fun H => QAdvOpNorm.liftG G alg (G.verify.run H)) :=
    good_liftG G alg (good_runTo Ω G.verify G.TV)
  have h2 := good_advRunTo G alg alg.t
  have h3 : Good Ω G.TS (fun H => QAdvOpNorm.liftG G alg (G.sample.run H)) :=
    good_liftG G alg (good_runTo Ω G.sample G.TS)
  exact (h1.mul h2).mul h3

/-- the isometry `I_A ⊗ |0⟩_rest` -/
def Jmat : Matrix (Full G alg) A ℂ := fun r a => if r.1 = a then restInit G alg r.2 else 0

lemma pulled_general (Y : Matrix (Full G alg) (Full G alg) ℂ) (a a' : A) :
    ((Jmat G alg)ᴴ * Y * Jmat G alg) a a' =
      ∑ r, ∑ r', star (restInit G alg r) * Y (a, r) (a', r') * restInit G alg r' := by
  have hJ : ∀ (y : Full G alg) (b : A),
      (Jmat G alg)ᴴ b y = if y.1 = b then star (restInit G alg y.2) else 0 := by
    intro y b
    simp only [conjTranspose_apply, Jmat]
    split_ifs <;> simp
  have hrow : ∀ x : Full G alg,
      ((Jmat G alg)ᴴ * Y) a x = ∑ r, star (restInit G alg r) * Y (a, r) x := by
    intro x
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · apply Finset.sum_congr rfl; intro r _; rw [hJ]; simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro r _; rw [hJ]; simp [hb]
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a']
  · simp only [hrow, Jmat, if_true, Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro b _ hb; apply Finset.sum_eq_zero; intro r _; simp [Jmat, hb]
  · simp

lemma pulledOp_eq (H : Ω.space.F) (Pr : Matrix (Full G alg) (Full G alg) ℂ) :
    pulledOp G alg H Pr =
      (Jmat G alg)ᴴ * ((QAdvOpNorm.jointU G alg H)ᴴ * Pr * QAdvOpNorm.jointU G alg H) *
        Jmat G alg := by
  ext a a'
  rw [pulled_general]
  rfl

lemma raise_pulledOp (Pr : Matrix (Full G alg) (Full G alg) ℂ) :
    Raise Ω (2 * (G.TS + alg.t + G.TV)) (fun H => pulledOp G alg H Pr) := by
  have hJ := good_jointU G alg
  have h := (((Good.const (Ω := Ω) (Jmat G alg)ᴴ).mul ((hJ.adj.mul (Good.const Pr)).mul hJ)).mul
    (Good.const (Jmat G alg))).1
  have heq : (fun H => pulledOp G alg H Pr) = fun H => (Jmat G alg)ᴴ *
      ((QAdvOpNorm.jointU G alg H)ᴴ * Pr * QAdvOpNorm.jointU G alg H) * Jmat G alg := by
    funext H; exact pulledOp_eq G alg H Pr
  rw [heq]
  exact h.mono (by omega)

lemma raise_gameOp : Raise Ω (2 * (G.TS + alg.t + G.TV)) (fun H => gameOp G alg H) := by
  have h1 := raise_pulledOp G alg (accProj G alg)
  have h2 := raise_pulledOp G alg (rejProj G alg)
  intro P v hv
  have e1 := h1 P v hv
  have e2 := h2 P v hv
  unfold gameOp
  rcases hk : G.kind with _ | _
  · simpa only [hk] using e1
  · have heq : act (fun H => match GameKind.decision with
        | .search => pulledOp G alg H (accProj G alg)
        | .decision => (1 / 2 : ℂ) • (pulledOp G alg H (accProj G alg) -
            pulledOp G alg H (rejProj G alg))) v =
        fun p => (1 / 2 : ℂ) * act (fun H => pulledOp G alg H (accProj G alg)) v p +
          (-(1 / 2) : ℂ) * act (fun H => pulledOp G alg H (rejProj G alg)) v p := by
      funext p
      simp only [act, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro z _; ring
    rw [heq]
    exact inL_lin _ _ _ _ e1 e2

lemma purOp_mulVec (v : Ω.space.F × A → ℂ) :
    purOp G alg *ᵥ v = act (fun H => gameOp G alg H) v := by
  funext p
  simp only [mulVec, dotProduct, purOp, act, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hb]
  · simp

lemma purOp_InL (P : ℕ) (v : Ω.space.F × A → ℂ) (hv : InL Ω P v) :
    InL Ω (P + G.r T) (purOp G alg *ᵥ v) := by
  rw [purOp_mulVec]
  refine (raise_gameOp G alg P v hv).mono ?_
  have := alg.ht
  simp only [Game.r]; omega

/-- Lemma B.1, second part. -/
theorem purOp_raise (P : ℕ) (v : Ω.space.F × A → ℂ)
    (hv : tensorId A (Ω.projLe P) *ᵥ v = v) :
    tensorId A (Ω.projLe (P + G.r T)) *ᵥ (purOp G alg *ᵥ v) = purOp G alg *ᵥ v := by
  rw [inL_iff] at hv ⊢
  exact purOp_InL G alg P v hv

end Lifts

end CX
namespace CX

lemma normSq_eq_norm_sq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    normSq v = ‖(toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [normSq, Complex.normSq_eq_norm_sq]

lemma normSq_nonneg' {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq v := by
  rw [normSq_eq_norm_sq]; positivity

lemma norm_mulVec_le {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖(toLp 2 (X *ᵥ v) : EuclideanSpace ℂ ι)‖ ≤ opNorm X * ‖(toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  have := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X).le_opNorm (toLp 2 v)
  simpa [opNorm] using this

lemma opNorm_nonneg' {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    0 ≤ opNorm X := norm_nonneg _

lemma opNorm_mul_le {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    opNorm (X * Y) ≤ opNorm X * opNorm Y := by
  unfold opNorm
  rw [map_mul]
  exact norm_mul_le _ _

lemma opNorm_le_of {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ v : ι → ℂ, normSq (X *ᵥ v) ≤ c ^ 2 * normSq v) : opNorm X ≤ c := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  have h1 := h (ofLp x)
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, toLp_ofLp] at h1
  have h2 : ‖(toEuclideanCLM (n := ι) (𝕜 := ℂ) X) x‖ = ‖(toLp 2 (X *ᵥ ofLp x) : EuclideanSpace ℂ ι)‖ := by
    rw [← ofLp_toEuclideanCLM, toLp_ofLp]
  rw [h2]
  have h3 : (c * ‖x‖) ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (by rw [h3]; exact h1)

lemma expect_norm_le {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖expect X v‖ ≤ opNorm X * normSq v := by
  have h1 : expect X v = inner ℂ (toLp 2 v : EuclideanSpace ℂ ι) (toLp 2 (X *ᵥ v)) := by
    rw [EuclideanSpace.inner_toLp_toLp, expect, dotProduct_comm]
  rw [h1, normSq_eq_norm_sq]
  calc ‖inner ℂ (toLp 2 v : EuclideanSpace ℂ ι) (toLp 2 (X *ᵥ v))‖
      ≤ ‖(toLp 2 v : EuclideanSpace ℂ ι)‖ * ‖(toLp 2 (X *ᵥ v) : EuclideanSpace ℂ ι)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖(toLp 2 v : EuclideanSpace ℂ ι)‖ * (opNorm X * ‖(toLp 2 v : EuclideanSpace ℂ ι)‖) :=
        mul_le_mul_of_nonneg_left (norm_mulVec_le X v) (norm_nonneg _)
    _ = opNorm X * ‖(toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by ring

lemma conj_pow_trace {n : Type} [Fintype n] [DecidableEq n] (U D : Matrix n n ℂ)
    (hU : star U * U = 1) (m : ℕ) : (U * D * star U) ^ m = U * D ^ m * star U := by
  induction m with
  | zero =>
    simp only [pow_zero, mul_one]
    have : U ∈ unitaryGroup n ℂ := mem_unitaryGroup_iff'.mpr hU
    exact (mem_unitaryGroup_iff.mp this).symm
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc U * D ^ m * star U * (U * D * star U) = U * D ^ m * (star U * U) * D * star U := by
          simp only [mul_assoc]
      _ = U * (D ^ m * D) * star U := by rw [hU]; simp only [mul_one, mul_assoc]

/-- `|tr(ρE)|^{2k} ≤ tr(E^{2k})` for a density matrix `ρ` and a Hermitian `E`. -/
lemma trace_density_mul_pow_le {n : Type} [Fintype n] [DecidableEq n] (ρ E : Matrix n n ℂ)
    (hρ : IsDensity ρ) (hE : E.IsHermitian) (k : ℕ) :
    ‖trace (ρ * E)‖ ^ (2 * k) ≤ (trace (E ^ (2 * k))).re := by
  obtain ⟨hρpsd, hρtr⟩ := hρ
  set lam := hE.eigenvalues with hlam
  have hU : (hE.eigenvectorUnitary : Matrix n n ℂ) ∈ unitaryGroup n ℂ := hE.eigenvectorUnitary.2
  set U : Matrix n n ℂ := (hE.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ lam) with hD
  have hspec : E = U * D * star U := by
    have := hE.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hUU' : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  set B := star U * ρ * U with hB
  have hBpsd : B.PosSemidef := by
    have := hρpsd.conjTranspose_mul_mul_same U
    simpa [B, star_eq_conjTranspose] using this
  have hq : ∀ i, 0 ≤ B i i := fun i => hBpsd.diag_nonneg
  have hq0 : ∀ i, 0 ≤ (B i i).re := fun i => by
    have := hq i; rw [Complex.le_def] at this; simpa using this.1
  have hqre : ∀ i, B i i = ((B i i).re : ℂ) := fun i => by
    have := hq i; rw [Complex.le_def] at this
    apply Complex.ext <;> simp [this.2.symm]
  have htrB : trace B = 1 := by
    rw [hB, Matrix.trace_mul_cycle, hUU', one_mul, hρtr]
  have hsum : ∑ i, (B i i).re = 1 := by
    have : (∑ i, B i i) = 1 := htrB
    have := congrArg Complex.re this
    simpa [Complex.re_sum] using this
  have hq1 : ∀ i, (B i i).re ≤ 1 := fun i => by
    rw [← hsum]; exact Finset.single_le_sum (fun j _ => hq0 j) (Finset.mem_univ i)
  have htr : trace (ρ * E) = ∑ i, B i i * (lam i : ℂ) := by
    have : trace (ρ * (U * D * star U)) = trace (B * D) := by
      rw [show ρ * (U * D * star U) = (ρ * U * D) * star U by simp only [mul_assoc]]
      rw [Matrix.trace_mul_comm]
      simp only [hB, mul_assoc]
    rw [hspec, this]
    simp [hD, Matrix.trace, Matrix.mul_diagonal]
  have htrE : trace (E ^ (2 * k)) = ∑ i, ((lam i : ℂ)) ^ (2 * k) := by
    rw [hspec, conj_pow_trace U D hUU, Matrix.trace_mul_cycle, hUU, one_mul, hD, diagonal_pow,
      trace_diagonal]
    simp
  have h1 : ‖trace (ρ * E)‖ ≤ ∑ i, (B i i).re * |lam i| := by
    rw [htr]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro i _
    rw [hqre i, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (hq0 i)]
    simp
  have h2 : (∑ i, (B i i).re * |lam i|) ^ (2 * k) ≤ ∑ i, (B i i).re * |lam i| ^ (2 * k) :=
    Real.pow_arith_mean_le_arith_mean_pow Finset.univ _ _ (fun i _ => hq0 i) hsum
      (fun i _ => abs_nonneg _) _
  have h3 : ∑ i, (B i i).re * |lam i| ^ (2 * k) ≤ ∑ i, lam i ^ (2 * k) := by
    apply Finset.sum_le_sum; intro i _
    rw [pow_mul, sq_abs, ← pow_mul]
    calc (B i i).re * lam i ^ (2 * k) ≤ 1 * lam i ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (hq1 i) ((even_two_mul k).pow_nonneg _)
      _ = _ := one_mul _
  have h4 : (trace (E ^ (2 * k))).re = ∑ i, lam i ^ (2 * k) := by
    rw [htrE, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    norm_cast
  calc ‖trace (ρ * E)‖ ^ (2 * k) ≤ (∑ i, (B i i).re * |lam i|) ^ (2 * k) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ = _ := h4.symm

end CX

namespace CX

lemma normSq_projMat_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (w : ι → ℂ) :
    normSq (projMat K *ᵥ w) ≤ normSq w := by
  rw [projMat_mulVec, normSq_eq_norm_sq, normSq_eq_norm_sq, toLp_ofLp]
  exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le (toLp 2 w)) 2

lemma normSq_prod {F Z : Type} [Fintype F] [Fintype Z] (v : F × Z → ℂ) :
    normSq v = ∑ z, normSq (fun H => v (H, z)) := by
  unfold normSq; rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma normSq_prod' {F Z : Type} [Fintype F] [Fintype Z] (v : F × Z → ℂ) :
    normSq v = ∑ H, normSq (fun z => v (H, z)) := by
  unfold normSq; rw [Fintype.sum_prod_type]

lemma opNorm_tensorId_projLe_le (Ω : BaseModel) (P : ℕ) (A : Type) [Fintype A]
    [DecidableEq A] : opNorm (tensorId A (Ω.projLe P)) ≤ 1 := by
  apply opNorm_le_of _ 1 zero_le_one
  intro v
  rw [one_pow, one_mul, normSq_prod, normSq_prod]
  apply Finset.sum_le_sum; intro a _
  have : (fun H => (tensorId A (Ω.projLe P) *ᵥ v) (H, a)) =
      Ω.projLe P *ᵥ (fun H => v (H, a)) := by
    funext H; rw [tensorId_mulVec_apply]
  rw [this, BaseModel.projLe]
  exact normSq_projMat_le _ _

lemma projMat_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) : (projMat K).IsHermitian := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.map_star' K.starProjection
  rw [(isSelfAdjoint_starProjection K).star_eq] at h
  unfold projMat Matrix.IsHermitian
  rw [← star_eq_conjTranspose]
  exact h.symm

lemma tensorId_projLe_isHermitian (Ω : BaseModel) (P : ℕ) (A : Type) [DecidableEq A] :
    (tensorId A (Ω.projLe P)).IsHermitian := by
  unfold tensorId Matrix.IsHermitian
  rw [conjTranspose_kronecker, conjTranspose_one, BaseModel.projLe,
    (projMat_isHermitian (Ω.L P)).eq]

lemma expect_sandwich {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ)
    (hX : X.IsHermitian) (v : ι → ℂ) (hv : X *ᵥ v = v) : expect (X * Y * X) v = expect Y v := by
  unfold expect
  rw [← mulVec_mulVec, ← mulVec_mulVec, hv, dotProduct_mulVec]
  congr 1
  rw [← hX.eq, ← star_mulVec, hv]

section Moments

variable {Ω : BaseModel} (G : Game Ω.space) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
  (alg : OnlineAlg G.Pub T A)

lemma opNorm_purOp_le (hG : G.WF) (halg : alg.WF) : opNorm (purOp G alg) ≤ 1 := by
  have h33 := (theorem_3_3 Ω.space G hG T A alg halg).1
  apply opNorm_le_of _ 1 zero_le_one
  intro v
  rw [one_pow, one_mul, normSq_prod', normSq_prod']
  apply Finset.sum_le_sum; intro H _
  have : (fun a => (purOp G alg *ᵥ v) (H, a)) = gameOp G alg H *ᵥ (fun a => v (H, a)) := by
    funext a; rw [purOp_mulVec]; rfl
  rw [this, normSq_eq_norm_sq, normSq_eq_norm_sq]
  have h1 := norm_mulVec_le (gameOp G alg H) (fun a => v (H, a))
  have h2 := (h33 H).2
  have h3 : ‖(toLp 2 (gameOp G alg H *ᵥ fun a => v (H, a)) : EuclideanSpace ℂ A)‖ ≤
      ‖(toLp 2 (fun a => v (H, a)) : EuclideanSpace ℂ A)‖ := by
    calc _ ≤ _ := h1
      _ ≤ 1 * ‖(toLp 2 (fun a => v (H, a)) : EuclideanSpace ℂ A)‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = _ := one_mul _
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

lemma sizeNorm_le_one (hG : G.WF) (halg : alg.WF) (P : ℕ) :
    sizeNorm (Ω.projLe P) (purOp G alg) ≤ 1 := by
  unfold sizeNorm
  have h1 := opNorm_tensorId_projLe_le Ω P A
  have h2 := opNorm_purOp_le G alg hG halg
  have h0 := opNorm_nonneg' (tensorId A (Ω.projLe P))
  have h0' := opNorm_nonneg' (purOp G alg)
  calc opNorm (tensorId A (Ω.projLe P) * purOp G alg * tensorId A (Ω.projLe P))
      ≤ opNorm (tensorId A (Ω.projLe P) * purOp G alg) * opNorm (tensorId A (Ω.projLe P)) :=
        opNorm_mul_le _ _
    _ ≤ (opNorm (tensorId A (Ω.projLe P)) * opNorm (purOp G alg)) *
          opNorm (tensorId A (Ω.projLe P)) :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) h0
    _ ≤ (1 * 1) * 1 := by
        apply mul_le_mul (mul_le_mul h1 h2 h0' zero_le_one) h1 h0 (by norm_num)
    _ = 1 := by ring

end Moments

lemma opSup_bdd (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (P T : ℕ) :
    BddAbove {x | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (alg : OnlineAlg G.Pub T A),
      alg.WF ∧ x = sizeNorm (Ω.projLe P) (purOp G alg)} := by
  refine ⟨1, ?_⟩
  rintro x ⟨A, _, _, alg, halg, rfl⟩
  exact sizeNorm_le_one G alg hG halg P

lemma le_opSup (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (P T : ℕ) {A : Type} [Fintype A]
    [DecidableEq A] (alg : OnlineAlg G.Pub T A) (halg : alg.WF) :
    sizeNorm (Ω.projLe P) (purOp G alg) ≤ opSup Ω G P T :=
  le_csSup (opSup_bdd Ω G hG P T) ⟨A, inferInstance, inferInstance, alg, halg, rfl⟩

lemma opSup_nonneg (Ω : BaseModel) (G : Game Ω.space) (P T : ℕ) : 0 ≤ opSup Ω G P T := by
  apply Real.sSup_nonneg
  rintro x ⟨A, _, _, alg, halg, rfl⟩
  exact opNorm_nonneg' _

lemma const_mem_L0 (Ω : BaseModel) (c : ℂ) :
    (toLp 2 (fun _ : Ω.space.F => c) : EuclideanSpace ℂ Ω.space.F) ∈ Ω.L 0 := by
  cases Ω with
  | qrom N M hN hM =>
    show (toLp 2 (fun _ : Fin N → Fin M => c) : EuclideanSpace ℂ (Fin N → Fin M)) ∈ funL N M 0
    set D0 : Fin N → Fin M := fun _ => ⟨0, hM⟩
    have hmem : fourierState N M D0 ∈ funL N M 0 :=
      Submodule.subset_span ⟨⟨D0, by simp [dbSize, D0]⟩, rfl⟩
    set κ : ℂ := ((Real.sqrt ((M : ℝ) ^ N))⁻¹ : ℂ)
    have hfs : fourierState N M D0 = toLp 2 (fun _ => κ) := by
      unfold fourierState; congr 1; funext H; simp [omega, D0, κ]
    have hne : κ ≠ 0 := by
      have h1 : (0 : ℝ) < (M : ℝ) ^ N := pow_pos (by exact_mod_cast hM) N
      have : (0 : ℝ) < Real.sqrt ((M : ℝ) ^ N) := Real.sqrt_pos.mpr h1
      simp [κ, this.ne']
    have : (toLp 2 (fun _ : Fin N → Fin M => c) : EuclideanSpace ℂ (Fin N → Fin M)) =
        (c / κ) • fourierState N M D0 := by
      rw [hfs]; ext H; simp [div_mul_cancel₀ c hne]
    rw [this]; exact Submodule.smul_mem _ _ hmem
  | qrpm N hN =>
    show (toLp 2 (fun _ : Equiv.Perm (Fin N) => c) : EuclideanSpace ℂ (Equiv.Perm (Fin N))) ∈
      permL N 0
    set α0 : Fin N → Option (Fin N) := fun _ => none
    have hpp : IsPartialPerm α0 := by intro x y z h; simp [α0] at h
    have hsz : ppSize α0 = 0 := by simp [ppSize, α0]
    have hmem : vState N α0 ∈ permL N 0 :=
      Submodule.subset_span ⟨⟨α0, hpp, by rw [hsz]⟩, rfl⟩
    set κ : ℂ := ((Real.sqrt ((Nat.factorial N : ℕ) : ℝ))⁻¹ : ℂ)
    have hcons : ∀ H, ppConsistent α0 H := by intro H x z h; simp [α0] at h
    have hfs : vState N α0 = toLp 2 (fun _ => κ) := by
      unfold vState; congr 1; funext H; simp [hcons H, hsz, κ]
    have hne : κ ≠ 0 := by
      have h1 : (0 : ℝ) < ((Nat.factorial N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos N
      have : (0 : ℝ) < Real.sqrt ((Nat.factorial N : ℕ) : ℝ) := Real.sqrt_pos.mpr h1
      simp [κ, this.ne']
    have : (toLp 2 (fun _ : Equiv.Perm (Fin N) => c) : EuclideanSpace ℂ (Equiv.Perm (Fin N))) =
        (c / κ) • vState N α0 := by
      rw [hfs]; ext H; simp [div_mul_cancel₀ c hne]
    rw [this]; exact Submodule.smul_mem _ _ hmem

/-- `|Ω_F⟩ ⊗ |a⟩` -/
noncomputable def v0 (F A : Type) [Fintype F] [DecidableEq A] (a : A) : F × A → ℂ :=
  fun p => if p.2 = a then ((Real.sqrt (Fintype.card F : ℝ))⁻¹ : ℂ) else 0

lemma v0_InL (Ω : BaseModel) {A : Type} [DecidableEq A] (a : A) :
    InL Ω 0 (v0 Ω.space.F A a) := by
  intro b
  by_cases h : b = a
  · simp only [v0, h, if_true]; exact const_mem_L0 Ω _
  · simp only [v0, h, if_false]; exact const_mem_L0 Ω 0

lemma normSq_unifc (F : Type) [Fintype F] [Nonempty F] :
    Complex.normSq ((Real.sqrt (Fintype.card F : ℝ))⁻¹ : ℂ) = 1 / (Fintype.card F : ℝ) := by
  have h0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) := by positivity
  rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt h0, one_div]

lemma normSq_v0 (F A : Type) [Fintype F] [Nonempty F] [Fintype A] [DecidableEq A] (a : A) :
    normSq (v0 F A a) = 1 := by
  rw [normSq_prod']
  have : ∀ H : F, normSq (fun z => v0 F A a (H, z)) = 1 / (Fintype.card F : ℝ) := by
    intro H
    unfold normSq v0
    simp only [apply_ite Complex.normSq, map_zero]
    rw [Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ _), normSq_unifc]
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp

section Moments2

variable {Ω : BaseModel} (G : Game Ω.space) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
  (alg : OnlineAlg G.Pub T A)

/-- `M_E^k (|Ω_F⟩ ⊗ |a⟩)` -/
noncomputable def vk (a : A) : ℕ → (Ω.space.F × A → ℂ)
  | 0 => v0 Ω.space.F A a
  | k + 1 => purOp G alg *ᵥ vk a k

lemma vk_apply (a : A) (k : ℕ) (p : Ω.space.F × A) :
    vk G alg a k p =
      ((Real.sqrt (Fintype.card Ω.space.F : ℝ))⁻¹ : ℂ) * ((gameOp G alg p.1) ^ k) p.2 a := by
  induction k generalizing p with
  | zero =>
    simp only [vk, v0, pow_zero, one_apply]
    split_ifs <;> simp
  | succ k ih =>
    show (purOp G alg *ᵥ vk G alg a k) p = _
    rw [purOp_mulVec]
    simp only [act, ih, pow_succ', Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _; ring

lemma vk_InL (a : A) (k : ℕ) : InL Ω (k * G.r T) (vk G alg a k) := by
  induction k with
  | zero =>
    show InL Ω (0 * G.r T) (v0 Ω.space.F A a)
    rw [zero_mul]; exact v0_InL Ω a
  | succ k ih =>
    have := purOp_InL G alg _ _ ih
    rwa [show k * G.r T + G.r T = (k + 1) * G.r T by ring] at this

lemma normSq_vk (hE : ∀ H, (gameOp G alg H).IsHermitian) (a : A) (k : ℕ) :
    normSq (vk G alg a k) =
      (1 / (Fintype.card Ω.space.F : ℝ)) * ∑ H, (((gameOp G alg H) ^ (2 * k)) a a).re := by
  rw [normSq_prod', Finset.mul_sum]
  apply Finset.sum_congr rfl; intro H _
  unfold normSq
  simp only [vk_apply, Complex.normSq_mul, normSq_unifc]
  rw [← Finset.mul_sum]
  congr 1
  have hk : (gameOp G alg H) ^ (2 * k) = ((gameOp G alg H) ^ k)ᴴ * (gameOp G alg H) ^ k := by
    rw [conjTranspose_pow, (hE H).eq, ← pow_add, two_mul]
  rw [hk, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [conjTranspose_apply, Complex.normSq_apply]
  simp [Complex.mul_re]

end Moments2

end CX

namespace CX

section T1

variable {Ω : BaseModel} {A : Type} [Fintype A] [DecidableEq A] {P : ℕ}

lemma offline_state_eq (off : Offline Ω.space A P) :
    off.state = act (fun H => off.circ.run H)
      (v0 Ω.space.F (A × (off.Z × Bool)) (off.a0, (off.z0, false))) := by
  funext p
  simp only [Offline.state, act, v0, mulVec, dotProduct, ket, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma offline_state_InL (off : Offline Ω.space A P) : InL Ω P off.state := by
  rw [offline_state_eq]
  have h := (good_runTo Ω off.circ off.p).1 0 _ (v0_InL Ω (off.a0, (off.z0, false)))
  exact h.mono (by have := off.hp; omega)

lemma postState_slice_mem (off : Offline Ω.space A P) (a : A) (zb : off.Z × Bool) :
    (toLp 2 (fun H => off.postState ((H, a), zb)) : EuclideanSpace ℂ Ω.space.F) ∈ Ω.L P := by
  have hs := offline_state_InL off (a, zb)
  by_cases hb : zb.2 = false
  · have : (toLp 2 (fun H => off.postState ((H, a), zb)) : EuclideanSpace ℂ Ω.space.F) =
        (((Real.sqrt off.postProb : ℝ) : ℂ)⁻¹) • toLp 2 (fun H => off.state (H, (a, zb))) := by
      ext H; simp [Offline.postState, hb, div_eq_inv_mul]
    rw [this]; exact Submodule.smul_mem _ _ hs
  · have : (toLp 2 (fun H => off.postState ((H, a), zb)) : EuclideanSpace ℂ Ω.space.F) = 0 := by
      ext H; simp [Offline.postState, hb]
    rw [this]; exact Submodule.zero_mem _

lemma tensor2_fix {Z : Type} [Fintype Z] [DecidableEq Z] (ψ : (Ω.space.F × A) × Z → ℂ)
    (h : ∀ a z, (toLp 2 (fun H => ψ ((H, a), z)) : EuclideanSpace ℂ Ω.space.F) ∈ Ω.L P) :
    tensorId Z (tensorId A (Ω.projLe P)) *ᵥ ψ = ψ := by
  funext p
  obtain ⟨⟨H, a⟩, z⟩ := p
  rw [tensorId_mulVec_apply, tensorId_mulVec_apply, BaseModel.projLe, projMat_mulVec]
  have := Submodule.starProjection_eq_self_iff.mpr (h a z)
  simp only at this ⊢
  rw [this]

lemma tensorId_mul' {ι Z : Type} [Fintype ι] [Fintype Z] [DecidableEq Z] (X Y : Matrix ι ι ℂ) :
    tensorId Z (X * Y) = tensorId Z X * tensorId Z Y := by
  unfold tensorId
  rw [← Matrix.mul_kronecker_mul, mul_one]

lemma tensorId_isHermitian' {ι Z : Type} [DecidableEq Z] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (tensorId Z X).IsHermitian := by
  unfold tensorId Matrix.IsHermitian
  rw [conjTranspose_kronecker, conjTranspose_one, hX.eq]

lemma opNorm_tensorId_le {ι Z : Type} [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z]
    (Y : Matrix ι ι ℂ) : opNorm (tensorId Z Y) ≤ opNorm Y := by
  apply opNorm_le_of _ _ (opNorm_nonneg' Y)
  intro v
  rw [normSq_prod, normSq_prod, Finset.mul_sum]
  apply Finset.sum_le_sum; intro z _
  have : (fun i => (tensorId Z Y *ᵥ v) (i, z)) = Y *ᵥ (fun i => v (i, z)) := by
    funext i; rw [tensorId_mulVec_apply]
  rw [this, normSq_eq_norm_sq, normSq_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le _ _) 2

lemma normSq_postState (off : Offline Ω.space A P) (hpp : 0 < off.postProb) :
    normSq off.postState = 1 := by
  unfold normSq
  have hs : ((Real.sqrt off.postProb : ℝ) : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.mpr hpp; exact_mod_cast this.ne'
  have key : ∀ (H : Ω.space.F) (a : A) (z : off.Z),
      ∑ b : Bool, Complex.normSq (off.postState ((H, a), (z, b))) =
        Complex.normSq (off.state (H, (a, (z, false)))) / off.postProb := by
    intro H a z
    rw [Fintype.sum_bool]
    simp only [Offline.postState, Bool.true_eq_false, if_false, if_true, map_zero, zero_add]
    rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt hpp.le]
  simp only [Fintype.sum_prod_type, key]
  simp only [← Finset.sum_div]
  rw [div_eq_one_iff_eq hpp.ne']
  rfl

lemma expect_tensor_le {Z : Type} [Fintype Z] [DecidableEq Z]
    (M : Matrix (Ω.space.F × A) (Ω.space.F × A) ℂ) (ψ : (Ω.space.F × A) × Z → ℂ)
    (hψ : tensorId Z (tensorId A (Ω.projLe P)) *ᵥ ψ = ψ) :
    ‖expect (tensorId Z M) ψ‖ ≤ sizeNorm (Ω.projLe P) M * normSq ψ := by
  have hH := tensorId_isHermitian' (Z := Z) _ (tensorId_projLe_isHermitian Ω P A)
  rw [← expect_sandwich _ _ hH ψ hψ, ← tensorId_mul', ← tensorId_mul']
  calc _ ≤ opNorm (tensorId Z (tensorId A (Ω.projLe P) * M * tensorId A (Ω.projLe P))) *
        normSq ψ := expect_norm_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (opNorm_tensorId_le _) (normSq_nonneg' _)

/-- upper bound: every bit-fixing advantage is at most the size-restricted norm -/
lemma bf_le_sizeNorm (G : Game Ω.space) (hG : G.WF) {T : ℕ} (alg : OnlineAlg G.Pub T A)
    (halg : alg.WF) (off : Offline Ω.space A P) (hoff : off.WF) (hpp : 0 < off.postProb) :
    advOf G.kind (winBF G alg off) ≤ sizeNorm (Ω.projLe P) (purOp G alg) := by
  rw [(theorem_3_3 Ω.space G hG T A alg halg).2.2.2 P off hoff hpp]
  have hfix := tensor2_fix off.postState (postState_slice_mem off)
  have := expect_tensor_le (purOp G alg) off.postState hfix
  rwa [normSq_postState off hpp, mul_one] at this

end T1

end CX

namespace CX

/-! ### generators: products of phase values -/

/-- `H ↦ ∏_{i<k} ω^{u_i H(x_i)}` for a query list `Q` -/
noncomputable def gen (Ω : OracleSpace) {k : ℕ} (Q : Fin k → Ω.X × Fin Ω.m) :
    EuclideanSpace ℂ Ω.F :=
  toLp 2 (fun H => ∏ i, Ω.phase H (Q i))

/-- span of the `k`-query phase products -/
noncomputable def Rk (Ω : OracleSpace) (k : ℕ) : Submodule ℂ (EuclideanSpace ℂ Ω.F) :=
  Submodule.span ℂ (Set.range (gen Ω (k := k)))

lemma mul_phase_mem (Ω : OracleSpace) {k : ℕ} (f : EuclideanSpace ℂ Ω.F) (hf : f ∈ Rk Ω k)
    (q : Ω.X × Fin Ω.m) :
    (toLp 2 (fun H => ofLp f H * Ω.phase H q) : EuclideanSpace ℂ Ω.F) ∈ Rk Ω (k + 1) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q, rfl⟩ := hx
    refine Submodule.subset_span ⟨Fin.snoc Q q, ?_⟩
    ext H; simp [gen, Fin.prod_univ_castSucc]
  | zero =>
    have : (toLp 2 (fun H => ofLp (0 : EuclideanSpace ℂ Ω.F) H * Ω.phase H q) :
        EuclideanSpace ℂ Ω.F) = 0 := by ext H; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (toLp 2 (fun H => ofLp (x + y) H * Ω.phase H q) : EuclideanSpace ℂ Ω.F) =
        toLp 2 (fun H => ofLp x H * Ω.phase H q) + toLp 2 (fun H => ofLp y H * Ω.phase H q) := by
      ext H; simp [add_mul]
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have : (toLp 2 (fun H => ofLp (c • x) H * Ω.phase H q) : EuclideanSpace ℂ Ω.F) =
        c • toLp 2 (fun H => ofLp x H * Ω.phase H q) := by
      ext H; simp [mul_assoc]
    rw [this]; exact Submodule.smul_mem _ _ hx

lemma phase_zero_label (Ω : OracleSpace) (H : Ω.F) (x : Ω.X) (h0 : 0 < Ω.m) :
    Ω.phase H (x, ⟨0, h0⟩) = 1 := by
  simp [OracleSpace.phase, omega]

lemma Rk_succ_le (Ω : OracleSpace) (k : ℕ) : Rk Ω k ≤ Rk Ω (k + 1) := by
  intro f hf
  have h0 : 0 < Ω.m := Fin.pos Ω.q0.2
  have := mul_phase_mem Ω f hf (Ω.q0.1, ⟨0, h0⟩)
  simp only [phase_zero_label Ω _ _ h0, mul_one, toLp_ofLp] at this
  exact this

lemma Rk_mono (Ω : OracleSpace) {k P : ℕ} (h : k ≤ P) : Rk Ω k ≤ Rk Ω P := by
  induction P with
  | zero => obtain rfl : k = 0 := by omega
            exact le_rfl
  | succ P ih =>
    rcases Nat.lt_or_ge k (P + 1) with hk | hk
    · exact (ih (by omega)).trans (Rk_succ_le Ω P)
    · obtain rfl : k = P + 1 := by omega
      exact le_rfl

lemma prod_mem_Rk (Ω : OracleSpace) (s : Finset Ω.X) (c : Ω.X → Ω.F → ℂ)
    (hc : ∀ x k (f : EuclideanSpace ℂ Ω.F), f ∈ Rk Ω k →
      (toLp 2 (fun H => ofLp f H * c x H) : EuclideanSpace ℂ Ω.F) ∈ Rk Ω (k + 1)) :
    (toLp 2 (fun H => ∏ x ∈ s, c x H) : EuclideanSpace ℂ Ω.F) ∈ Rk Ω s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine Submodule.subset_span ⟨Fin.elim0, ?_⟩
    ext H; simp only [gen, PiLp.toLp_apply, Finset.prod_empty]; exact Fin.prod_univ_zero _
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    have := hc a _ _ ih
    convert this using 2
    funext H
    rw [Finset.prod_insert ha, mul_comm]

lemma omega_add' (m a b : ℕ) : omega m (a + b) = omega m a * omega m b := by
  unfold omega; push_cast; rw [← Complex.exp_add]; congr 1; ring

lemma omega_zero' (m : ℕ) : omega m 0 = 1 := by simp [omega]

lemma omega_sum' {ι : Type} (m : ℕ) (s : Finset ι) (a : ι → ℕ) :
    omega m (∑ i ∈ s, a i) = ∏ i ∈ s, omega m (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [omega_zero']
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, omega_add', ih]

lemma funL_le_Rk (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (P : ℕ) :
    funL N M P ≤ Rk (qromSpace N M hN hM) P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨D, hD⟩, rfl⟩
  dsimp only
  set s := Finset.univ.filter (fun x => (D x : ℕ) ≠ 0) with hs
  have h1 := prod_mem_Rk (qromSpace N M hN hM) s
    (fun x H => (qromSpace N M hN hM).phase H (x, D x))
    (fun x k f hf => mul_phase_mem _ f hf _)
  have h2 : s.card ≤ P := hD
  set κ : ℂ := ((Real.sqrt ((M : ℝ) ^ N))⁻¹ : ℂ)
  have h3 : fourierState N M D = κ • (toLp 2 (fun H => ∏ x ∈ s,
      (qromSpace N M hN hM).phase H (x, D x)) : EuclideanSpace ℂ (Fin N → Fin M)) := by
    unfold fourierState
    ext H
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [omega_sum']
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => (D x : ℕ) ≠ 0)]
    rw [Finset.prod_eq_one (s := Finset.univ.filter (fun x => ¬ (D x : ℕ) ≠ 0)), mul_one]
    · rfl
    · intro x hx
      simp only [Finset.mem_filter, not_not] at hx
      rw [hx.2, zero_mul, omega_zero']
  have key : fourierState N M D ∈ Rk (qromSpace N M hN hM) P := by
    rw [h3]; exact Submodule.smul_mem _ _ (Rk_mono _ h2 h1)
  exact key

/-- orthogonality of characters: `Σ_u ω_N^{u k} = 0` unless `N ∣ k` -/
lemma omega_geom_sum (N k : ℕ) (hN : 0 < N) (hk : ¬ N ∣ k) :
    ∑ u : Fin N, omega N ((u : ℕ) * k) = 0 := by
  set ζ := omega N k
  have hpow : ∀ u : ℕ, omega N (u * k) = ζ ^ u := by
    intro u; unfold ζ omega; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζN : ζ ^ N = 1 := by
    rw [← hpow]; unfold omega
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((N * k : ℕ) : ℂ) / (N : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  have hζ1 : ζ ≠ 1 := by
    intro h
    unfold ζ omega at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h2 : (k : ℂ) = n * N := by
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h' : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (2 * Real.pi * Complex.I) * (n * N) := by
        rw [div_eq_iff hN'] at hn; rw [hn]; ring
      exact mul_left_cancel₀ hpi h'
    have h3 : (k : ℤ) = n * N := by exact_mod_cast h2
    apply hk
    have : (N : ℤ) ∣ (k : ℤ) := ⟨n, by rw [h3]; ring⟩
    exact_mod_cast this
  rw [Fin.sum_univ_eq_sum_range (fun u => omega N (u * k)) N]
  simp only [hpow]
  rw [geom_sum_eq hζ1, hζN, sub_self, zero_div]

lemma indicator_eq_sum (N : ℕ) (hN : 0 < N) (h z : Fin N) :
    (if h = z then (1 : ℂ) else 0) =
      ∑ u : Fin N, ((1 / (N : ℂ)) * omega N ((u : ℕ) * (N - (z : ℕ)))) *
        omega N ((u : ℕ) * (h : ℕ)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcomb : ∀ u : Fin N, ((1 / (N : ℂ)) * omega N ((u : ℕ) * (N - (z : ℕ)))) *
      omega N ((u : ℕ) * (h : ℕ)) = (1 / (N : ℂ)) * omega N ((u : ℕ) * (N - (z : ℕ) + h)) := by
    intro u; rw [mul_assoc, ← omega_add']; congr 2; ring
  simp only [hcomb]
  rw [← Finset.mul_sum]
  have hz := z.2
  have hh := h.2
  by_cases hhz : h = z
  · subst hhz
    rw [if_pos rfl]
    have : ∀ u : Fin N, omega N ((u : ℕ) * (N - (h : ℕ) + h)) = 1 := by
      intro u
      rw [show N - (h : ℕ) + h = N by omega]
      unfold omega
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (((u : ℕ) * N : ℕ) : ℂ) / (N : ℂ) =
        ((u : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
      exact Complex.exp_nat_mul_two_pi_mul_I _
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  · rw [if_neg hhz, omega_geom_sum N _ hN, mul_zero]
    intro hd
    obtain ⟨c, hc⟩ := hd
    have hne : (h : ℕ) ≠ z := fun e => hhz (Fin.ext e)
    rcases Nat.lt_or_ge c 2 with hc2 | hc2
    · interval_cases c <;> omega
    · have : N * 2 ≤ N * c := Nat.mul_le_mul_left N hc2
      omega

lemma permL_le_Rk (N : ℕ) (hN : 0 < N) (P : ℕ) : permL N P ≤ Rk (qrpmSpace N hN) P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨α, hα, hsz⟩, rfl⟩
  dsimp only
  classical
  set s := Finset.univ.filter (fun x => (α x).isSome) with hs
  set zf : Fin N → Fin N := fun x => (α x).getD ⟨0, hN⟩
  let c : Fin N → Equiv.Perm (Fin N) → ℂ := fun x H =>
    ∑ u : Fin N, ((1 / (N : ℂ)) * omega N ((u : ℕ) * (N - (zf x : ℕ)))) *
      (qrpmSpace N hN).phase H (x, u)
  have hc : ∀ x k (f : EuclideanSpace ℂ (Equiv.Perm (Fin N))), f ∈ Rk (qrpmSpace N hN) k →
      (toLp 2 (fun H => ofLp f H * c x H) : EuclideanSpace ℂ _) ∈ Rk (qrpmSpace N hN) (k + 1) := by
    intro x k f hf
    have : (toLp 2 (fun H => ofLp f H * c x H) : EuclideanSpace ℂ (Equiv.Perm (Fin N))) =
        ∑ u : Fin N, ((1 / (N : ℂ)) * omega N ((u : ℕ) * (N - (zf x : ℕ)))) •
          (toLp 2 (fun H => ofLp f H * (qrpmSpace N hN).phase H (x, u)) :
            EuclideanSpace ℂ (Equiv.Perm (Fin N))) := by
      ext H
      simp only [c, PiLp.toLp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring
    rw [this]
    exact Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (mul_phase_mem (qrpmSpace N hN) f hf (x, u))
  have h1 := prod_mem_Rk (qrpmSpace N hN) s c hc
  have h2 : s.card ≤ P := hsz
  have hcx : ∀ x H, c x H = if H x = zf x then 1 else 0 := by
    intro x H
    rw [indicator_eq_sum N hN (H x) (zf x)]
    rfl
  have hcons : ∀ H, ppConsistent α H ↔ ∀ x ∈ s, H x = zf x := by
    intro H
    constructor
    · intro hH x hx
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hx
      obtain ⟨z, hz⟩ := hx
      simp only [zf, hz, Option.getD_some]
      exact hH x z hz
    · intro hH x z hz
      have hx : x ∈ s := by simp [hs, hz]
      have := hH x hx
      simp only [zf, hz, Option.getD_some] at this
      exact this
  set κ : ℂ := ((Real.sqrt ((Nat.factorial (N - ppSize α) : ℕ) : ℝ))⁻¹ : ℂ)
  have h3 : vState N α = κ • (toLp 2 (fun H => ∏ x ∈ s, c x H) :
      EuclideanSpace ℂ (Equiv.Perm (Fin N))) := by
    unfold vState
    ext H
    simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, hcx]
    rw [Finset.prod_boole]
    by_cases hH : ppConsistent α H
    · rw [if_pos hH, if_pos ((hcons H).mp hH), mul_one]
    · rw [if_neg hH, if_neg (fun h' => hH ((hcons H).mpr h')), mul_zero]
  have key : vState N α ∈ Rk (qrpmSpace N hN) P := by
    rw [h3]; exact Submodule.smul_mem _ _ (Rk_mono _ h2 h1)
  exact key

lemma L_le_Rk (Ω : BaseModel) (P : ℕ) : Ω.L P ≤ Rk Ω.space P := by
  cases Ω with
  | qrom N M hN hM => exact funL_le_Rk N M hN hM P
  | qrpm N hN => exact permL_le_Rk N hN P

end CX

namespace CX

section DFacts

variable (Ω : BaseModel)

lemma Dexact_le' (j : ℕ) : Ω.Dexact j ≤ Ω.L j := by
  unfold BaseModel.Dexact
  split_ifs with h
  · subst h; exact le_rfl
  · exact inf_le_left

lemma Dexact_orth {i j : ℕ} (h : i < j) (u v : EuclideanSpace ℂ Ω.space.F)
    (hu : u ∈ Ω.Dexact i) (hv : v ∈ Ω.Dexact j) : inner ℂ u v = 0 := by
  have hv' : v ∈ (Ω.L (j - 1))ᗮ := by
    unfold BaseModel.Dexact at hv
    rw [if_neg (by omega)] at hv
    exact hv.2
  have hu' : u ∈ Ω.L (j - 1) := L_mono Ω (by omega) (Dexact_le' Ω i hu)
  exact (Submodule.mem_orthogonal _ _).mp hv' u hu'

lemma Dexact_perp_L {i j : ℕ} (h : i < j) (u v : EuclideanSpace ℂ Ω.space.F)
    (hu : u ∈ Ω.L i) (hv : v ∈ Ω.Dexact j) : inner ℂ u v = 0 := by
  have hv' : v ∈ (Ω.L (j - 1))ᗮ := by
    unfold BaseModel.Dexact at hv
    rw [if_neg (by omega)] at hv
    exact hv.2
  exact (Submodule.mem_orthogonal _ _).mp hv' u (L_mono Ω (by omega) hu)

lemma starProj_split {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (K L : Submodule ℂ E) (hKL : K ≤ L) (f : E) :
    L.starProjection f = K.starProjection f + (L ⊓ Kᗮ).starProjection f := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact L.add_mem (hKL (K.starProjection_apply_mem f))
      (Submodule.mem_inf.mp ((L ⊓ Kᗮ).starProjection_apply_mem f)).1
  · intro w hw
    have hL := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hKL
    rw [← hL] at hw
    obtain ⟨wK, hwK, wD, hwD, rfl⟩ := Submodule.mem_sup.mp hw
    have hwD' : wD ∈ L ⊓ Kᗮ := by rw [inf_comm]; exact hwD
    have hPD : (L ⊓ Kᗮ).starProjection f ∈ Kᗮ :=
      (Submodule.mem_inf.mp ((L ⊓ Kᗮ).starProjection_apply_mem f)).2
    have e1 : inner ℂ (f - K.starProjection f) wK = 0 :=
      Submodule.starProjection_inner_eq_zero (K := K) f wK hwK
    have e2 : inner ℂ ((L ⊓ Kᗮ).starProjection f) wK = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hPD wK hwK, map_zero]
    have e3 : inner ℂ (f - (L ⊓ Kᗮ).starProjection f) wD = 0 :=
      Submodule.starProjection_inner_eq_zero (K := L ⊓ Kᗮ) f wD hwD'
    have e4 : inner ℂ (K.starProjection f) wD = 0 :=
      (Submodule.mem_orthogonal _ _).mp (Submodule.mem_inf.mp hwD').2 _
        (K.starProjection_apply_mem f)
    have : f - (K.starProjection f + (L ⊓ Kᗮ).starProjection f) =
        (f - K.starProjection f) - (L ⊓ Kᗮ).starProjection f := by abel
    rw [inner_add_right, this, inner_sub_left, e1, e2, sub_zero, zero_add]
    have : f - K.starProjection f - (L ⊓ Kᗮ).starProjection f =
        (f - (L ⊓ Kᗮ).starProjection f) - K.starProjection f := by abel
    rw [this, inner_sub_left, e3, e4, sub_zero]

lemma starProj_sum (m : ℕ) (f : EuclideanSpace ℂ Ω.space.F) :
    ∑ j ∈ Finset.range (m + 1), (Ω.Dexact j).starProjection f = (Ω.L m).starProjection f := by
  induction m with
  | zero => simp [BaseModel.Dexact]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, starProj_split (Ω.L m) (Ω.L (m + 1)) (L_mono Ω (by omega)) f]
    congr 2
    all_goals (unfold BaseModel.Dexact; rw [if_neg (by omega), Nat.add_sub_cancel])

end DFacts

end CX

namespace CX

lemma basis_expand {ι : Type} [Fintype ι] [DecidableEq ι] (x : EuclideanSpace ℂ ι) :
    x = ∑ i0, (ofLp x i0) • (toLp 2 (fun i => if i = i0 then (1 : ℂ) else 0) :
      EuclideanSpace ℂ ι) := by
  ext i
  simp [Finset.sum_apply]

lemma qrom_basis_mem (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (H1 : Fin N → Fin M) :
    (toLp 2 (fun i : Fin N → Fin M => if i = H1 then (1 : ℂ) else 0) :
      EuclideanSpace ℂ (Fin N → Fin M)) ∈ funL N M N := by
  set κ : ℂ := ((Real.sqrt ((M : ℝ) ^ N))⁻¹ : ℂ) with hκ
  have hκ0 : κ ≠ 0 := by
    have h1 : (0 : ℝ) < (M : ℝ) ^ N := pow_pos (by exact_mod_cast hM) N
    have : (0 : ℝ) < Real.sqrt ((M : ℝ) ^ N) := Real.sqrt_pos.mpr h1
    simp [κ, this.ne']
  set c : Fin N → Fin M → ℂ := fun x u =>
    (1 / (M : ℂ)) * omega M ((u : ℕ) * (M - (H1 x : ℕ))) with hc
  have hind : ∀ H : Fin N → Fin M, (if H = H1 then (1 : ℂ) else 0) =
      ∑ D : Fin N → Fin M, (∏ x, c x (D x)) * omega M (∑ x, (D x : ℕ) * (H x : ℕ)) := by
    intro H
    have h1 : (if H = H1 then (1 : ℂ) else 0) = ∏ x, (if H x = H1 x then (1 : ℂ) else 0) := by
      rw [Finset.prod_boole]
      congr 1
      apply propext
      constructor
      · rintro rfl; intro x _; rfl
      · intro h; funext x; exact h x (Finset.mem_univ x)
    rw [h1]
    simp only [indicator_eq_sum M hM (H _) (H1 _)]
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl; intro D _
    rw [omega_sum', ← Finset.prod_mul_distrib]
  have heq : (toLp 2 (fun i : Fin N → Fin M => if i = H1 then (1 : ℂ) else 0) :
      EuclideanSpace ℂ (Fin N → Fin M)) =
      ∑ D : Fin N → Fin M, ((∏ x, c x (D x)) / κ) • fourierState N M D := by
    ext H
    rw [PiLp.toLp_apply, hind H]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, fourierState, PiLp.toLp_apply]
    apply Finset.sum_congr rfl; intro D _
    rw [← hκ]
    field_simp
  rw [heq]
  refine Submodule.sum_mem _ fun D _ => Submodule.smul_mem _ _ ?_
  apply Submodule.subset_span
  refine ⟨⟨D, ?_⟩, rfl⟩
  unfold dbSize
  calc (Finset.univ.filter fun x => (D x : ℕ) ≠ 0).card ≤ Finset.univ.card :=
        Finset.card_filter_le _ _
    _ = N := by simp

lemma perm_basis_mem (N : ℕ) (hN : 0 < N) (H1 : Equiv.Perm (Fin N)) :
    (toLp 2 (fun i : Equiv.Perm (Fin N) => if i = H1 then (1 : ℂ) else 0) :
      EuclideanSpace ℂ (Equiv.Perm (Fin N))) ∈ permL N N := by
  set α0 : Fin N → Option (Fin N) := fun x => some (H1 x)
  have hpp : IsPartialPerm α0 := by
    intro x y z hx hy
    simp only [α0, Option.some.injEq] at hx hy
    exact H1.injective (hx.trans hy.symm)
  have hsz : ppSize α0 = N := by simp [ppSize, α0]
  have hcons : ∀ H, ppConsistent α0 H ↔ H = H1 := by
    intro H
    constructor
    · intro h; ext x; exact congrArg Fin.val (h x (H1 x) rfl)
    · rintro rfl x z hz; simp only [α0, Option.some.injEq] at hz; exact hz
  have heq : vState N α0 =
      (toLp 2 (fun i : Equiv.Perm (Fin N) => if i = H1 then (1 : ℂ) else 0) :
        EuclideanSpace ℂ (Equiv.Perm (Fin N))) := by
    unfold vState
    ext H
    simp only [PiLp.toLp_apply]
    by_cases h : H = H1
    · rw [if_pos ((hcons H).mpr h), if_pos h, hsz, Nat.sub_self]; simp
    · rw [if_neg (fun h' => h ((hcons H).mp h')), if_neg h]
  rw [← heq]
  exact Submodule.subset_span ⟨⟨α0, hpp, by rw [hsz]⟩, rfl⟩


lemma L_top (Ω : BaseModel) : Ω.L Ω.dom = ⊤ := by
  cases Ω with
  | qrom N M hN hM =>
    show funL N M N = ⊤
    rw [Submodule.eq_top_iff']
    intro x
    rw [basis_expand x]
    exact Submodule.sum_mem _ fun H0 _ => Submodule.smul_mem _ _ (qrom_basis_mem N M hN hM H0)
  | qrpm N hN =>
    show permL N N = ⊤
    rw [Submodule.eq_top_iff']
    intro x
    rw [basis_expand x]
    exact Submodule.sum_mem _ fun H0 _ => Submodule.smul_mem _ _ (perm_basis_mem N hN H0)

lemma decomp (Ω : BaseModel) (f : EuclideanSpace ℂ Ω.space.F) :
    ∑ j ∈ Finset.range (Ω.dom + 1), (Ω.Dexact j).starProjection f = f := by
  rw [starProj_sum, L_top]
  exact Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top

end CX

namespace CX

section Main46

variable {Ω : BaseModel} {A Aux : Type} [Fintype A] [DecidableEq A] [Fintype Aux] [DecidableEq Aux]

/-- inner products of vectors on `(F × A) × Aux` via slices -/
lemma dot_slices (u w : (Ω.space.F × A) × Aux → ℂ) :
    star u ⬝ᵥ w = ∑ a, ∑ x, inner ℂ (toLp 2 (fun H => u ((H, a), x)) : EuclideanSpace ℂ Ω.space.F)
      (toLp 2 (fun H => w ((H, a), x))) := by
  simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro H _
  ring

/-- the exact-size components `ψ_j` -/
noncomputable def comp (j : ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) : (Ω.space.F × A) × Aux → ℂ :=
  fun p => ofLp ((Ω.Dexact j).starProjection (toLp 2 (fun H => ψ ((H, p.1.2), p.2)))) p.1.1

lemma comp_slice (j : ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) (a : A) (x : Aux) :
    (toLp 2 (fun H => comp j ψ ((H, a), x)) : EuclideanSpace ℂ Ω.space.F) =
      (Ω.Dexact j).starProjection (toLp 2 (fun H => ψ ((H, a), x))) := by
  ext H; simp [comp]

lemma comp_mem (j : ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) (a : A) (x : Aux) :
    (toLp 2 (fun H => comp j ψ ((H, a), x)) : EuclideanSpace ℂ Ω.space.F) ∈ Ω.Dexact j := by
  rw [comp_slice]; exact Submodule.starProjection_apply_mem _ _

lemma comp_sum (ψ : (Ω.space.F × A) × Aux → ℂ) :
    ∑ j ∈ Finset.range (Ω.dom + 1), comp j ψ = ψ := by
  funext p
  obtain ⟨⟨H, a⟩, x⟩ := p
  have := congrArg (fun v : EuclideanSpace ℂ Ω.space.F => ofLp v H)
    (decomp Ω (toLp 2 (fun H' => ψ ((H', a), x))))
  simpa [comp, Finset.sum_apply] using this

lemma comp_orth {j k : ℕ} (hjk : j ≠ k) (ψ φ : (Ω.space.F × A) × Aux → ℂ) :
    star (comp j ψ) ⬝ᵥ comp k φ = 0 := by
  rw [dot_slices]
  apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro x _
  rcases lt_or_gt_of_ne hjk with h | h
  · exact Dexact_orth Ω h _ _ (comp_mem j ψ a x) (comp_mem k φ a x)
  · rw [← inner_conj_symm, Dexact_orth Ω h _ _ (comp_mem k φ a x) (comp_mem j ψ a x), map_zero]

lemma perp_comp {P j : ℕ} (hPj : P < j) (w ψ : (Ω.space.F × A) × Aux → ℂ)
    (hw : ∀ a x, (toLp 2 (fun H => w ((H, a), x)) : EuclideanSpace ℂ Ω.space.F) ∈ Ω.L P) :
    star (comp j ψ) ⬝ᵥ w = 0 := by
  rw [dot_slices]
  apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro x _
  rw [← inner_conj_symm, Dexact_perp_L Ω hPj _ _ (hw a x) (comp_mem j ψ a x), map_zero]

lemma Lam_comp (ψ : (Ω.space.F × A) × Aux → ℂ) :
    tensorId Aux (tensorId A Ω.Lam) *ᵥ ψ =
      ∑ j ∈ Finset.range (Ω.dom + 1), (j : ℂ) • comp j ψ := by
  funext p
  obtain ⟨⟨H, a⟩, x⟩ := p
  rw [tensorId_mulVec_apply, tensorId_mulVec_apply]
  simp only [BaseModel.Lam, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro j _
  congr 1
  simp only [comp, BaseModel.projEq, projMat_mulVec]

end Main46

end CX

namespace CX

section Main46b

variable {Ω : BaseModel} {A Aux : Type} [Fintype A] [DecidableEq A] [Fintype Aux] [DecidableEq Aux]

def InL2 (Ω : BaseModel) (P : ℕ) {A Aux : Type} (w : (Ω.space.F × A) × Aux → ℂ) : Prop :=
  ∀ a x, (toLp 2 (fun H => w ((H, a), x)) : EuclideanSpace ℂ Ω.space.F) ∈ Ω.L P

lemma InL2.mono {P Q : ℕ} (h : P ≤ Q) {w : (Ω.space.F × A) × Aux → ℂ} (hw : InL2 Ω P w) :
    InL2 Ω Q w := fun a x => L_mono Ω h (hw a x)

lemma InL2_sum {P : ℕ} {ι : Type} (s : Finset ι) (w : ι → (Ω.space.F × A) × Aux → ℂ)
    (hw : ∀ i ∈ s, InL2 Ω P (w i)) : InL2 Ω P (∑ i ∈ s, w i) := by
  intro a x
  have : (toLp 2 (fun H => (∑ i ∈ s, w i) ((H, a), x)) : EuclideanSpace ℂ Ω.space.F) =
      ∑ i ∈ s, toLp 2 (fun H => w i ((H, a), x)) := by
    ext H; simp [Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i hi => hw i hi a x

lemma comp_InL2 (j : ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) : InL2 Ω j (comp j ψ) :=
  fun a x => Dexact_le' Ω j (comp_mem j ψ a x)

lemma X_InL2 (G : Game Ω.space) {T : ℕ} (alg : OnlineAlg G.Pub T A) (P : ℕ)
    (w : (Ω.space.F × A) × Aux → ℂ) (hw : InL2 Ω P w) :
    InL2 Ω (P + G.r T) (tensorId Aux (purOp G alg) *ᵥ w) := by
  intro a x
  have hx : InL Ω P (fun p : Ω.space.F × A => w (p, x)) := fun a' => hw a' x
  have e : (fun H => (tensorId Aux (purOp G alg) *ᵥ w) ((H, a), x)) =
      fun H => (purOp G alg *ᵥ fun p => w (p, x)) (H, a) := by
    funext H; rw [tensorId_mulVec_apply]
  rw [e]; exact purOp_InL G alg P _ hx a

lemma dot_star_comm {ι : Type} [Fintype ι] (v w : ι → ℂ) :
    star v ⬝ᵥ w = star (star w ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  apply Finset.sum_congr rfl; intro i _; ring

lemma dot_orth_sum {ι V : Type} [Fintype V] (s : Finset ι) (v : ι → V → ℂ)
    (h : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → star (v i) ⬝ᵥ v k = 0) :
    star (∑ i ∈ s, v i) ⬝ᵥ (∑ k ∈ s, v k) = ∑ i ∈ s, star (v i) ⬝ᵥ v i := by
  rw [star_sum, sum_dotProduct]
  apply Finset.sum_congr rfl; intro i hi
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · intro k hk hki; exact h i hi k hk (Ne.symm hki)
  · intro hi'; exact absurd hi hi'

lemma dot_orth_sum_left {ι V : Type} [Fintype V] (s : Finset ι) (v : ι → V → ℂ)
    (h : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → star (v i) ⬝ᵥ v k = 0) (k : ι) (hk : k ∈ s) :
    star (∑ i ∈ s, v i) ⬝ᵥ v k = star (v k) ⬝ᵥ v k := by
  rw [star_sum, sum_dotProduct, Finset.sum_eq_single k]
  · intro i hi hik; exact h i hi k hk hik
  · intro hk'; exact absurd hk hk'

noncomputable def ublk (Ω : BaseModel) (r m : ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) :
    (Ω.space.F × A) × Aux → ℂ :=
  ∑ j ∈ (Finset.range (Ω.dom + 1)).filter (fun j => j / r = m), comp j ψ

lemma ublk_sum (r : ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) :
    ∑ m ∈ Finset.range (Ω.dom + 1), ublk Ω r m ψ = ψ := by
  unfold ublk
  rw [Finset.sum_fiberwise_of_maps_to (g := fun j => j / r), comp_sum]
  intro j hj
  simp only [Finset.mem_range] at hj ⊢
  exact lt_of_le_of_lt (Nat.div_le_self j r) hj

lemma ublk_InL2 {r : ℕ} (hr : 1 ≤ r) (m : ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) :
    InL2 Ω ((m + 1) * r - 1) (ublk Ω r m ψ) := by
  apply InL2_sum; intro j hj
  simp only [Finset.mem_filter] at hj
  apply (comp_InL2 j ψ).mono
  have h1 : j < (m + 1) * r := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mp (by omega : j / r < m + 1)
    exact this
  omega

lemma ublk_perp {r : ℕ} (m P : ℕ) (hP : P < m * r) (ψ w : (Ω.space.F × A) × Aux → ℂ)
    (hw : InL2 Ω P w) : star (ublk Ω r m ψ) ⬝ᵥ w = 0 := by
  unfold ublk
  rw [star_sum, sum_dotProduct]
  apply Finset.sum_eq_zero; intro j hj
  simp only [Finset.mem_filter] at hj
  have : m * r ≤ j := by rw [← hj.2]; exact Nat.div_mul_le_self j r
  exact perp_comp (by omega) w ψ hw

lemma comp_orth' (r m : ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) :
    ∀ i ∈ (Finset.range (Ω.dom + 1)).filter (fun j => j / r = m),
    ∀ k ∈ (Finset.range (Ω.dom + 1)).filter (fun j => j / r = m), i ≠ k →
      star (comp i ψ) ⬝ᵥ comp k ψ = 0 := fun i _ k _ hik => comp_orth hik ψ ψ

lemma ublk_orth (r : ℕ) {m m' : ℕ} (hmm : m ≠ m') (ψ : (Ω.space.F × A) × Aux → ℂ) :
    star (ublk Ω r m ψ) ⬝ᵥ ublk Ω r m' ψ = 0 := by
  unfold ublk
  rw [star_sum, sum_dotProduct]
  apply Finset.sum_eq_zero; intro j hj
  rw [dotProduct_sum]
  apply Finset.sum_eq_zero; intro k hk
  simp only [Finset.mem_filter] at hj hk
  exact comp_orth (fun h => hmm (by rw [← hj.2, ← hk.2, h])) ψ ψ

lemma ublk_normSq (r m : ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) :
    star (ublk Ω r m ψ) ⬝ᵥ ublk Ω r m ψ =
      ∑ j ∈ (Finset.range (Ω.dom + 1)).filter (fun j => j / r = m),
        star (comp j ψ) ⬝ᵥ comp j ψ := by
  unfold ublk
  exact dot_orth_sum _ _ (comp_orth' r m ψ)

lemma comp_total (ψ : (Ω.space.F × A) × Aux → ℂ) :
    star ψ ⬝ᵥ ψ = ∑ j ∈ Finset.range (Ω.dom + 1), star (comp j ψ) ⬝ᵥ comp j ψ := by
  conv_lhs => rw [← comp_sum ψ]
  exact dot_orth_sum _ _ (fun i _ k _ hik => comp_orth hik ψ ψ)

lemma Lam_expect (ψ : (Ω.space.F × A) × Aux → ℂ) :
    expect (tensorId Aux (tensorId A Ω.Lam)) ψ =
      ∑ j ∈ Finset.range (Ω.dom + 1), (j : ℂ) * (star (comp j ψ) ⬝ᵥ comp j ψ) := by
  unfold expect
  rw [Lam_comp, dotProduct_sum]
  apply Finset.sum_congr rfl; intro j hj
  rw [dotProduct_smul, smul_eq_mul]
  congr 1
  have := dot_orth_sum_left _ _ (fun i _ k _ hik => comp_orth hik ψ ψ) j hj
  rw [comp_sum] at this
  exact this

end Main46b

end CX

namespace CX

section Main46c

variable {Ω : BaseModel} {A Aux : Type} [Fintype A] [DecidableEq A] [Fintype Aux] [DecidableEq Aux]

lemma purOp_herm' (G : Game Ω.space) (hG : G.WF) {T : ℕ} (alg : OnlineAlg G.Pub T A)
    (halg : alg.WF) : (purOp G alg).IsHermitian := by
  have hE := fun H => ((theorem_3_3 _ G hG T A alg halg).1 H).1
  ext r c
  simp only [conjTranspose_apply, purOp]
  by_cases h : r.1 = c.1
  · rw [if_pos h.symm, if_pos h, h]
    have := congrFun (congrFun (hE c.1).eq r.2) c.2
    rw [conjTranspose_apply] at this
    exact this
  · rw [if_neg (fun h' => h h'.symm), if_neg h, star_zero]

lemma normSq_re_dot {ι : Type} [Fintype ι] (v : ι → ℂ) : normSq v = (star v ⬝ᵥ v).re := by
  simp only [normSq, dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.normSq_apply, Complex.mul_re]
  simp [Complex.conj_re, Complex.conj_im]


end Main46c

end CX

namespace CX

section FA

variable {Ω : BaseModel} {A Aux : Type} [Fintype A] [DecidableEq A] [Fintype Aux] [DecidableEq Aux]

noncomputable def nrm {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ‖(toLp 2 v : EuclideanSpace ℂ ι)‖

lemma nrm_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ nrm v := norm_nonneg _

lemma nrm_sq {ι : Type} [Fintype ι] (v : ι → ℂ) : nrm v ^ 2 = normSq v := by
  rw [normSq_eq_norm_sq]; rfl

lemma herm_swap {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (v w : ι → ℂ) :
    star (X *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (X *ᵥ w) := by
  rw [star_mulVec, ← dotProduct_mulVec, hX.eq]

lemma herm_re_symm {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (v w : ι → ℂ) :
    (star w ⬝ᵥ (X *ᵥ v)).re = (star v ⬝ᵥ (X *ᵥ w)).re := by
  rw [dot_star_comm, herm_swap X hX]
  simp [Complex.conj_re]

lemma herm_im_zero {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ (X *ᵥ v)).im = 0 := by
  have h := dot_star_comm v (X *ᵥ v)
  rw [herm_swap X hX] at h
  have h2 := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at h2
  linarith

lemma tri_identity {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian)
    (w : ℕ → ι → ℂ) (n : ℕ) :
    (star (∑ l ∈ Finset.range n, w l) ⬝ᵥ (X *ᵥ ∑ l ∈ Finset.range n, w l)).re =
      ∑ l ∈ Finset.range n, ((star (w l) ⬝ᵥ (X *ᵥ w l)).re +
        2 * (star (∑ i ∈ Finset.range l, w i) ⬝ᵥ (X *ᵥ w l)).re) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    have hsym := herm_re_symm X hX (∑ l ∈ Finset.range n, w l) (w n)
    simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add, Complex.add_re]
    linarith [hsym]

lemma dot_le_nrm {ι : Type} [Fintype ι] (u w : ι → ℂ) : ‖star u ⬝ᵥ w‖ ≤ nrm u * nrm w := by
  have h1 : star u ⬝ᵥ w = inner ℂ (toLp 2 u : EuclideanSpace ℂ ι) (toLp 2 w) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h1]; exact norm_inner_le_norm _ _

lemma offdiag_le (G : Game Ω.space) {T : ℕ} (alg : OnlineAlg G.Pub T A) (P : ℕ)
    (u v : (Ω.space.F × A) × Aux → ℂ) (hu : InL2 Ω P u) (hv : InL2 Ω P v) :
    ‖star u ⬝ᵥ (tensorId Aux (purOp G alg) *ᵥ v)‖ ≤
      sizeNorm (Ω.projLe P) (purOp G alg) * nrm u * nrm v := by
  set PP := tensorId Aux (tensorId A (Ω.projLe P)) with hPP
  have hPPH : PP.IsHermitian := tensorId_isHermitian' _ (tensorId_projLe_isHermitian Ω P A)
  have hu' : PP *ᵥ u = u := tensor2_fix u hu
  have hv' : PP *ᵥ v = v := tensor2_fix v hv
  set Y := tensorId Aux (tensorId A (Ω.projLe P) * purOp G alg * tensorId A (Ω.projLe P)) with hY
  have e : star u ⬝ᵥ (tensorId Aux (purOp G alg) *ᵥ v) = star u ⬝ᵥ (Y *ᵥ v) := by
    rw [hY, tensorId_mul', tensorId_mul', ← mulVec_mulVec, ← mulVec_mulVec, ← hPP, hv',
      ← herm_swap PP hPPH, hu']
  rw [e]
  calc ‖star u ⬝ᵥ (Y *ᵥ v)‖ ≤ nrm u * nrm (Y *ᵥ v) := dot_le_nrm _ _
    _ ≤ nrm u * (opNorm Y * nrm v) :=
        mul_le_mul_of_nonneg_left (norm_mulVec_le Y v) (nrm_nonneg _)
    _ ≤ nrm u * (sizeNorm (Ω.projLe P) (purOp G alg) * nrm v) := by
        apply mul_le_mul_of_nonneg_left _ (nrm_nonneg _)
        exact mul_le_mul_of_nonneg_right (opNorm_tensorId_le _) (nrm_nonneg _)
    _ = _ := by ring

/-- sums of exact-size components -/
noncomputable def csum (s : Finset ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) :
    (Ω.space.F × A) × Aux → ℂ := ∑ j ∈ s, comp j ψ

lemma csum_normSq (s : Finset ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) :
    normSq (csum s ψ) = ∑ j ∈ s, normSq (comp j ψ) := by
  rw [normSq_re_dot, csum, dot_orth_sum _ _ (fun i _ k _ hik => comp_orth hik ψ ψ),
    Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _; rw [normSq_re_dot]

lemma csum_InL2 (s : Finset ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) (P : ℕ)
    (hs : ∀ j ∈ s, j ≤ P) : InL2 Ω P (csum s ψ) :=
  InL2_sum _ _ fun j hj => (comp_InL2 j ψ).mono (hs j hj)

lemma comp_normSq_total (ψ : (Ω.space.F × A) × Aux → ℂ) :
    ∑ j ∈ Finset.range (Ω.dom + 1), normSq (comp j ψ) = normSq ψ := by
  have := csum_normSq (Finset.range (Ω.dom + 1)) ψ
  rw [csum, comp_sum] at this
  exact this.symm

lemma csum_normSq_le (s : Finset ℕ) (hs : s ⊆ Finset.range (Ω.dom + 1))
    (ψ : (Ω.space.F × A) × Aux → ℂ) : normSq (csum s ψ) ≤ normSq ψ := by
  rw [csum_normSq, ← comp_normSq_total]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun j _ _ => normSq_nonneg' _

lemma Lam_re (ψ : (Ω.space.F × A) × Aux → ℂ) :
    (expect (tensorId Aux (tensorId A Ω.Lam)) ψ).re =
      ∑ j ∈ Finset.range (Ω.dom + 1), (j : ℝ) * normSq (comp j ψ) := by
  rw [Lam_expect, Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [normSq_re_dot]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]

lemma sum_fib (S : Finset ℕ) (g : ℕ → ℕ) (T : Finset ℕ) (hg : ∀ j ∈ S, g j ∈ T) (f : ℕ → ℝ) :
    ∑ m ∈ T, ∑ j ∈ S.filter (fun j => g j = m), f j = ∑ j ∈ S, f j :=
  Finset.sum_fiberwise_of_maps_to hg f

end FA

end CX

namespace CX

/-- real-sequence estimate behind the off-block terms -/
lemma seqA (N : ℕ) (n : ℕ → ℝ) (hn0 : ∀ m, 0 ≤ n m)
    (hn1 : ∑ m ∈ Finset.range (N + 1), n m ^ 2 = 1) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) (W : ℝ)
    (hwL : ∑ m ∈ Finset.range N, w m * n (m + 1) ^ 2 ≤ W) (τ κ : ℝ) (hτ : 0 ≤ τ) (hκ : 0 ≤ κ) :
    ∑ m ∈ Finset.range N, (τ + κ * Real.sqrt (w m)) * (n (m + 1) ^ 2 + 2 * n m * n (m + 1)) ≤
      (3 - n 0 ^ 2) * τ + 3 * κ * Real.sqrt W := by
  have hsplit := hn1
  rw [Finset.sum_range_succ'] at hsplit
  have hs1 : ∑ m ∈ Finset.range N, n (m + 1) ^ 2 = 1 - n 0 ^ 2 := by linarith
  have hs2 : ∑ m ∈ Finset.range N, n m ^ 2 ≤ 1 := by
    rw [← hn1, Finset.sum_range_succ]
    linarith [sq_nonneg (n N)]
  have hs1' : ∑ m ∈ Finset.range N, n (m + 1) ^ 2 ≤ 1 := by
    rw [hs1]; linarith [sq_nonneg (n 0)]
  -- τ part
  have hτp : ∑ m ∈ Finset.range N, τ * (n (m + 1) ^ 2 + 2 * n m * n (m + 1)) ≤
      (3 - n 0 ^ 2) * τ := by
    have h1 : ∀ m, n (m + 1) ^ 2 + 2 * n m * n (m + 1) ≤ 2 * n (m + 1) ^ 2 + n m ^ 2 := by
      intro m; nlinarith [sq_nonneg (n m - n (m + 1))]
    calc ∑ m ∈ Finset.range N, τ * (n (m + 1) ^ 2 + 2 * n m * n (m + 1))
        ≤ ∑ m ∈ Finset.range N, τ * (2 * n (m + 1) ^ 2 + n m ^ 2) :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h1 m) hτ
      _ = τ * (2 * ∑ m ∈ Finset.range N, n (m + 1) ^ 2 + ∑ m ∈ Finset.range N, n m ^ 2) := by
          have e1 : ∀ m, τ * (2 * n (m + 1) ^ 2 + n m ^ 2) =
              (τ * 2) * n (m + 1) ^ 2 + τ * n m ^ 2 := fun m => by ring
          simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ τ * (2 * (1 - n 0 ^ 2) + 1) := by
          rw [hs1]; exact mul_le_mul_of_nonneg_left (by linarith) hτ
      _ ≤ (3 - n 0 ^ 2) * τ := by nlinarith [sq_nonneg (n 0)]
  -- κ part
  set b : ℕ → ℝ := fun m => Real.sqrt (w m) * n (m + 1) with hb
  have hb2 : ∑ m ∈ Finset.range N, b m ^ 2 ≤ W := by
    calc ∑ m ∈ Finset.range N, b m ^ 2 = ∑ m ∈ Finset.range N, w m * n (m + 1) ^ 2 := by
          apply Finset.sum_congr rfl; intro m _
          simp only [hb]; rw [mul_pow, Real.sq_sqrt (hw m)]
      _ ≤ W := hwL
  have hW0 : 0 ≤ W := le_trans (Finset.sum_nonneg fun m _ => sq_nonneg (b m)) hb2
  have hc1 : ∑ m ∈ Finset.range N, b m * n (m + 1) ≤ Real.sqrt W := by
    calc _ ≤ Real.sqrt (∑ m ∈ Finset.range N, b m ^ 2) *
          Real.sqrt (∑ m ∈ Finset.range N, n (m + 1) ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt W * 1 := by
          apply mul_le_mul (Real.sqrt_le_sqrt hb2) _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_one]; exact hs1'
      _ = Real.sqrt W := mul_one _
  have hc2 : ∑ m ∈ Finset.range N, n m * b m ≤ Real.sqrt W := by
    calc _ ≤ Real.sqrt (∑ m ∈ Finset.range N, n m ^ 2) *
          Real.sqrt (∑ m ∈ Finset.range N, b m ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ 1 * Real.sqrt W := by
          apply mul_le_mul _ (Real.sqrt_le_sqrt hb2) (Real.sqrt_nonneg _) zero_le_one
          rw [Real.sqrt_le_one]; exact hs2
      _ = Real.sqrt W := one_mul _
  have hκp : ∑ m ∈ Finset.range N, κ * Real.sqrt (w m) * (n (m + 1) ^ 2 + 2 * n m * n (m + 1)) =
      κ * (∑ m ∈ Finset.range N, b m * n (m + 1) + 2 * ∑ m ∈ Finset.range N, n m * b m) := by
    have e1 : ∀ m, κ * Real.sqrt (w m) * (n (m + 1) ^ 2 + 2 * n m * n (m + 1)) =
        κ * (b m * n (m + 1)) + (κ * 2) * (n m * b m) := fun m => by simp only [hb]; ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hsum : ∑ m ∈ Finset.range N, (τ + κ * Real.sqrt (w m)) *
      (n (m + 1) ^ 2 + 2 * n m * n (m + 1)) =
      ∑ m ∈ Finset.range N, τ * (n (m + 1) ^ 2 + 2 * n m * n (m + 1)) +
      ∑ m ∈ Finset.range N, κ * Real.sqrt (w m) * (n (m + 1) ^ 2 + 2 * n m * n (m + 1)) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro m _; ring
  rw [hsum, hκp]
  have : κ * (∑ m ∈ Finset.range N, b m * n (m + 1) + 2 * ∑ m ∈ Finset.range N, n m * b m) ≤
      κ * (3 * Real.sqrt W) := mul_le_mul_of_nonneg_left (by linarith) hκ
  linarith

/-- Cauchy–Schwarz with the constant sequence -/
lemma seqB (c : ℕ) (p Q : ℕ → ℝ) (hQ : ∀ l, 0 ≤ Q l) (W : ℝ)
    (hQL : ∑ l ∈ Finset.range c, Q l * p l ^ 2 ≤ W) :
    ∑ l ∈ Finset.range c, Real.sqrt (Q l) * p l ≤ Real.sqrt c * Real.sqrt W := by
  calc ∑ l ∈ Finset.range c, Real.sqrt (Q l) * p l
      = ∑ l ∈ Finset.range c, 1 * (Real.sqrt (Q l) * p l) := by simp
    _ ≤ Real.sqrt (∑ l ∈ Finset.range c, (1 : ℝ) ^ 2) *
        Real.sqrt (∑ l ∈ Finset.range c, (Real.sqrt (Q l) * p l) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt c * Real.sqrt W := by
        apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · simp
        · apply Real.sqrt_le_sqrt
          calc _ = ∑ l ∈ Finset.range c, Q l * p l ^ 2 := by
                apply Finset.sum_congr rfl; intro l _; rw [mul_pow, Real.sq_sqrt (hQ l)]
            _ ≤ W := hQL

end CX

namespace CX

section FB

variable {Ω : BaseModel} {A Aux : Type} [Fintype A] [DecidableEq A] [Fintype Aux] [DecidableEq Aux]

lemma band1 (G : Game Ω.space) {T : ℕ} (alg : OnlineAlg G.Pub T A) {r : ℕ} (hr1 : 1 ≤ r)
    (hGr : G.r T ≤ r) (ψ : (Ω.space.F × A) × Aux → ℂ) (m m' : ℕ) (hmm : m' + 2 ≤ m) :
    star (ublk Ω r m ψ) ⬝ᵥ (tensorId Aux (purOp G alg) *ᵥ ublk Ω r m' ψ) = 0 := by
  apply ublk_perp m ((m' + 1) * r - 1 + G.r T) _ ψ _
    (X_InL2 G alg _ _ (ublk_InL2 hr1 m' ψ))
  have ha : 1 ≤ (m' + 1) * r := Nat.mul_pos (by omega) (by omega)
  have hb : (m' + 1) * r + r ≤ m * r := by nlinarith
  generalize (m' + 1) * r = a at *
  generalize m * r = b at *
  omega

lemma band2 (G : Game Ω.space) (hG : G.WF) {T : ℕ} (alg : OnlineAlg G.Pub T A) (halg : alg.WF)
    {r : ℕ} (hr1 : 1 ≤ r) (hGr : G.r T ≤ r) (ψ : (Ω.space.F × A) × Aux → ℂ) (m m' : ℕ)
    (hmm : m + 2 ≤ m') :
    star (ublk Ω r m ψ) ⬝ᵥ (tensorId Aux (purOp G alg) *ᵥ ublk Ω r m' ψ) = 0 := by
  have hXH : (tensorId Aux (purOp G alg)).IsHermitian :=
    tensorId_isHermitian' _ (purOp_herm' G hG alg halg)
  rw [← herm_swap _ hXH, dot_star_comm, band1 G alg hr1 hGr ψ m' m hmm, star_zero]

lemma ublk_eq_csum (r m : ℕ) (ψ : (Ω.space.F × A) × Aux → ℂ) :
    ublk Ω r m ψ = csum ((Finset.range (Ω.dom + 1)).filter (fun j => j / r = m)) ψ := rfl

lemma partA (G : Game Ω.space) (hG : G.WF) {T : ℕ} (alg : OnlineAlg G.Pub T A)
    (halg : alg.WF) (τ κ Δ : ℝ) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hΔ : 0 < Δ)
    (hh : ∀ P : ℕ, sizeNorm (Ω.projLe P) (purOp G alg) ≤ τ + κ * Real.sqrt (P / Δ))
    (r : ℕ) (hr1 : 1 ≤ r) (hGr : G.r T ≤ r) (ψ : (Ω.space.F × A) × Aux → ℂ)
    (hψ : normSq ψ = 1) :
    |(star ψ ⬝ᵥ (tensorId Aux (purOp G alg) *ᵥ ψ)).re -
      (star (ublk Ω r 0 ψ) ⬝ᵥ (tensorId Aux (purOp G alg) *ᵥ ublk Ω r 0 ψ)).re| ≤
      (3 - normSq (ublk Ω r 0 ψ)) * τ + 3 * κ *
        Real.sqrt (2 * (∑ j ∈ Finset.range (Ω.dom + 1), (j : ℝ) * normSq (comp j ψ)) / Δ) := by
  set X := tensorId Aux (purOp G alg) with hXdef
  have hXH : X.IsHermitian := tensorId_isHermitian' _ (purOp_herm' G hG alg halg)
  set N := Ω.dom with hN
  set u : ℕ → (Ω.space.F × A) × Aux → ℂ := fun m => ublk Ω r m ψ with hu
  set S := Finset.range (N + 1) with hS
  set L := ∑ j ∈ S, (j : ℝ) * normSq (comp j ψ) with hL
  have htri := tri_identity X hXH u (N + 1)
  have hsumu : ∑ l ∈ Finset.range (N + 1), u l = ψ := ublk_sum r ψ
  rw [hsumu, Finset.sum_range_succ'] at htri
  simp only [Finset.range_zero, Finset.sum_empty, star_zero, zero_dotProduct, Complex.zero_re,
    mul_zero, add_zero] at htri
  have hA : ∀ m, star (∑ i ∈ Finset.range (m + 1), u i) ⬝ᵥ (X *ᵥ u (m + 1)) =
      star (u m) ⬝ᵥ (X *ᵥ u (m + 1)) := by
    intro m
    rw [Finset.sum_range_succ, star_add, add_dotProduct, star_sum, sum_dotProduct,
      Finset.sum_eq_zero, zero_add]
    intro i hi
    simp only [Finset.mem_range] at hi
    exact band2 G hG alg halg hr1 hGr ψ i (m + 1) (by omega)
  simp only [hA] at htri
  set P : ℕ → ℕ := fun m => (m + 1 + 1) * r - 1 with hP
  set w : ℕ → ℝ := fun m => ((P m : ℕ) : ℝ) / Δ with hw
  set n : ℕ → ℝ := fun m => nrm (u m) with hn
  have hterm : ∀ m, |(star (u (m + 1)) ⬝ᵥ (X *ᵥ u (m + 1))).re +
      2 * (star (u m) ⬝ᵥ (X *ᵥ u (m + 1))).re| ≤
      (τ + κ * Real.sqrt (w m)) * (n (m + 1) ^ 2 + 2 * n m * n (m + 1)) := by
    intro m
    have hum1 : InL2 Ω (P m) (u (m + 1)) := ublk_InL2 hr1 (m + 1) ψ
    have hum : InL2 Ω (P m) (u m) := (ublk_InL2 hr1 m ψ).mono (by
      simp only [hP]
      have : (m + 1) * r ≤ (m + 1 + 1) * r := Nat.mul_le_mul_right r (by omega)
      omega)
    have h1 := offdiag_le G alg (P m) (u (m + 1)) (u (m + 1)) hum1 hum1
    have h2 := offdiag_le G alg (P m) (u m) (u (m + 1)) hum hum1
    have hs := hh (P m)
    have hn0 : ∀ k, 0 ≤ n k := fun k => nrm_nonneg _
    have e1 : |(star (u (m + 1)) ⬝ᵥ (X *ᵥ u (m + 1))).re| ≤
        (τ + κ * Real.sqrt (w m)) * n (m + 1) ^ 2 := by
      calc _ ≤ ‖star (u (m + 1)) ⬝ᵥ (X *ᵥ u (m + 1))‖ := Complex.abs_re_le_norm _
        _ ≤ sizeNorm (Ω.projLe (P m)) (purOp G alg) * n (m + 1) * n (m + 1) := h1
        _ ≤ (τ + κ * Real.sqrt (w m)) * n (m + 1) * n (m + 1) := by
            apply mul_le_mul_of_nonneg_right _ (hn0 _)
            exact mul_le_mul_of_nonneg_right hs (hn0 _)
        _ = _ := by ring
    have e2 : |(star (u m) ⬝ᵥ (X *ᵥ u (m + 1))).re| ≤
        (τ + κ * Real.sqrt (w m)) * (n m * n (m + 1)) := by
      calc _ ≤ ‖star (u m) ⬝ᵥ (X *ᵥ u (m + 1))‖ := Complex.abs_re_le_norm _
        _ ≤ sizeNorm (Ω.projLe (P m)) (purOp G alg) * n m * n (m + 1) := h2
        _ ≤ (τ + κ * Real.sqrt (w m)) * n m * n (m + 1) := by
            apply mul_le_mul_of_nonneg_right _ (hn0 _)
            exact mul_le_mul_of_nonneg_right hs (hn0 _)
        _ = _ := by ring
    calc _ ≤ |(star (u (m + 1)) ⬝ᵥ (X *ᵥ u (m + 1))).re| +
          |2 * (star (u m) ⬝ᵥ (X *ᵥ u (m + 1))).re| := abs_add_le _ _
      _ ≤ _ := by
          rw [abs_mul, abs_two]
          nlinarith [e1, e2]
  have hdiff : |(star ψ ⬝ᵥ (X *ᵥ ψ)).re - (star (u 0) ⬝ᵥ (X *ᵥ u 0)).re| ≤
      ∑ m ∈ Finset.range N, (τ + κ * Real.sqrt (w m)) * (n (m + 1) ^ 2 + 2 * n m * n (m + 1)) := by
    rw [htri, add_sub_cancel_right]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => hterm m)
  -- the norms of the blocks
  have hnsq : ∀ m, n m ^ 2 = ∑ j ∈ S.filter (fun j => j / r = m), normSq (comp j ψ) := by
    intro m
    simp only [hn, hu]
    rw [nrm_sq, ublk_eq_csum, csum_normSq]
  have hmaps : ∀ j ∈ S, j / r ∈ Finset.range (N + 1) := by
    intro j hj
    simp only [hS, Finset.mem_range] at hj ⊢
    exact lt_of_le_of_lt (Nat.div_le_self j r) hj
  have hn1 : ∑ m ∈ Finset.range (N + 1), n m ^ 2 = 1 := by
    simp only [hnsq]
    rw [sum_fib S (fun j => j / r) _ hmaps, comp_normSq_total, hψ]
  have hwL : ∑ m ∈ Finset.range N, w m * n (m + 1) ^ 2 ≤ 2 * L / Δ := by
    have hstep : ∀ m, w m * n (m + 1) ^ 2 ≤
        ∑ j ∈ S.filter (fun j => j / r = m + 1), 2 * (j : ℝ) / Δ * normSq (comp j ψ) := by
      intro m
      rw [hnsq, Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      simp only [Finset.mem_filter] at hj
      have h1 : (m + 1) * r ≤ j := by rw [← hj.2]; exact Nat.div_mul_le_self j r
      have h2 : P m ≤ 2 * j := by
        simp only [hP]
        have : (m + 1 + 1) * r ≤ 2 * ((m + 1) * r) := by nlinarith
        omega
      have h3 : ((P m : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast h2
      simp only [hw]
      apply mul_le_mul_of_nonneg_right _ (normSq_nonneg' _)
      exact div_le_div_of_nonneg_right h3 hΔ.le
    calc _ ≤ ∑ m ∈ Finset.range N,
          ∑ j ∈ S.filter (fun j => j / r = m + 1), 2 * (j : ℝ) / Δ * normSq (comp j ψ) :=
          Finset.sum_le_sum fun m _ => hstep m
      _ ≤ ∑ m ∈ Finset.range (N + 1),
          ∑ j ∈ S.filter (fun j => j / r = m), 2 * (j : ℝ) / Δ * normSq (comp j ψ) := by
          rw [Finset.sum_range_succ' _ N]
          have : 0 ≤ ∑ j ∈ S.filter (fun j => j / r = 0), 2 * (j : ℝ) / Δ * normSq (comp j ψ) :=
            Finset.sum_nonneg fun j _ =>
              mul_nonneg (div_nonneg (by positivity) hΔ.le) (normSq_nonneg' _)
          linarith
      _ = ∑ j ∈ S, 2 * (j : ℝ) / Δ * normSq (comp j ψ) := sum_fib S (fun j => j / r) _ hmaps _
      _ = 2 * L / Δ := by
          rw [hL, Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro j _; ring
  have hseq := seqA N n (fun m => nrm_nonneg _) hn1 w
    (fun m => div_nonneg (Nat.cast_nonneg _) hΔ.le) (2 * L / Δ) hwL τ κ hτ hκ.le
  have hn0sq : n 0 ^ 2 = normSq (u 0) := nrm_sq _
  rw [hn0sq] at hseq
  exact hdiff.trans hseq

end FB

end CX

namespace CX

/-- dyadic level of a size `j` relative to the threshold `q` -/
def lev (q j : ℕ) : ℕ := if j < q then 0 else Nat.log 2 (j / q) + 1

lemma lev_zero_iff {q j : ℕ} : lev q j = 0 ↔ j < q := by
  unfold lev; split_ifs with h <;> simp [h]

lemma lev_upper {q j : ℕ} (hq : 1 ≤ q) : j < 2 ^ (lev q j) * q := by
  unfold lev
  split_ifs with h
  · simpa using h
  · have h1 : j / q < 2 ^ (Nat.log 2 (j / q) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp h1

lemma lev_lower {q j : ℕ} (hq : 1 ≤ q) (h : 1 ≤ lev q j) : 2 ^ (lev q j - 1) * q ≤ j := by
  by_cases h' : j < q
  · have : lev q j = 0 := lev_zero_iff.mpr h'
    omega
  · have hl : lev q j = Nat.log 2 (j / q) + 1 := by unfold lev; rw [if_neg h']
    rw [hl, Nat.add_sub_cancel]
    have hj : q ≤ j := by omega
    have h1 : 2 ^ Nat.log 2 (j / q) ≤ j / q :=
      Nat.pow_log_le_self 2 (Nat.div_pos hj (by omega)).ne'
    calc 2 ^ Nat.log 2 (j / q) * q ≤ j / q * q := Nat.mul_le_mul_right q h1
      _ ≤ j := Nat.div_mul_le_self j q

lemma lev_le_clog {q r j : ℕ} (hq : 1 ≤ q) (hj : j < r) : lev q j ≤ Nat.clog 2 r := by
  unfold lev
  split_ifs with h
  · exact Nat.zero_le _
  · have hj' : q ≤ j := by omega
    have hjq : j / q < 2 ^ Nat.clog 2 r := by
      calc j / q ≤ j := Nat.div_le_self j q
        _ < r := hj
        _ ≤ 2 ^ Nat.clog 2 r := Nat.le_pow_clog (by norm_num) r
    have : Nat.log 2 (j / q) < Nat.clog 2 r :=
      Nat.log_lt_of_lt_pow (Nat.div_pos hj' (by omega)).ne' hjq
    omega

/-- threshold estimates -/
lemma thr_hi (τ κ Δ : ℝ) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hΔ : 0 < Δ) (P : ℕ)
    (hP : P < max 1 ⌈Δ * τ ^ 2 / κ ^ 2⌉₊) : κ * Real.sqrt (P / Δ) ≤ τ := by
  have hPx : (P : ℝ) ≤ Δ * τ ^ 2 / κ ^ 2 := by
    rcases Nat.lt_or_ge P 1 with h | h
    · have : P = 0 := by omega
      subst this; simp only [Nat.cast_zero]; positivity
    · have h2 : P < ⌈Δ * τ ^ 2 / κ ^ 2⌉₊ := by
        rcases le_total 1 ⌈Δ * τ ^ 2 / κ ^ 2⌉₊ with h' | h'
        · rw [max_eq_right h'] at hP; exact hP
        · rw [max_eq_left h'] at hP; omega
      exact (Nat.lt_ceil.mp h2).le
  have h1 : (P : ℝ) / Δ ≤ (τ / κ) ^ 2 := by
    rw [div_le_iff₀ hΔ, div_pow]
    calc (P : ℝ) ≤ Δ * τ ^ 2 / κ ^ 2 := hPx
      _ = τ ^ 2 / κ ^ 2 * Δ := by ring
  have h2 : Real.sqrt (P / Δ) ≤ τ / κ := by
    calc Real.sqrt (P / Δ) ≤ Real.sqrt ((τ / κ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = τ / κ := Real.sqrt_sq (div_nonneg hτ hκ.le)
  calc κ * Real.sqrt (P / Δ) ≤ κ * (τ / κ) := mul_le_mul_of_nonneg_left h2 hκ.le
    _ = τ := by field_simp

lemma thr_lo (τ κ Δ : ℝ) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hΔ : 0 < Δ) (P : ℕ)
    (hP : max 1 ⌈Δ * τ ^ 2 / κ ^ 2⌉₊ ≤ P) : τ ≤ κ * Real.sqrt (P / Δ) := by
  have hPx : Δ * τ ^ 2 / κ ^ 2 ≤ (P : ℝ) := by
    calc Δ * τ ^ 2 / κ ^ 2 ≤ (⌈Δ * τ ^ 2 / κ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (P : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hP
  have h1 : (τ / κ) ^ 2 ≤ (P : ℝ) / Δ := by
    rw [le_div_iff₀ hΔ, div_pow]
    calc τ ^ 2 / κ ^ 2 * Δ = Δ * τ ^ 2 / κ ^ 2 := by ring
      _ ≤ (P : ℝ) := hPx
  have h2 : τ / κ ≤ Real.sqrt (P / Δ) := by
    calc τ / κ = Real.sqrt ((τ / κ) ^ 2) := (Real.sqrt_sq (div_nonneg hτ hκ.le)).symm
      _ ≤ Real.sqrt (P / Δ) := Real.sqrt_le_sqrt h1
  calc τ = κ * (τ / κ) := by field_simp
    _ ≤ κ * Real.sqrt (P / Δ) := mul_le_mul_of_nonneg_left h2 hκ.le

end CX

namespace CX

section FD

variable {Ω : BaseModel} {A Aux : Type} [Fintype A] [DecidableEq A] [Fintype Aux] [DecidableEq Aux]

lemma csum_orth (s s' : Finset ℕ) (hd : ∀ j ∈ s, ∀ k ∈ s', j ≠ k)
    (ψ : (Ω.space.F × A) × Aux → ℂ) : star (csum s ψ) ⬝ᵥ csum s' ψ = 0 := by
  unfold csum
  rw [star_sum, sum_dotProduct]
  apply Finset.sum_eq_zero; intro j hj
  rw [dotProduct_sum]
  apply Finset.sum_eq_zero; intro k hk
  exact comp_orth (hd j hj k hk) ψ ψ

lemma partB (G : Game Ω.space) (hG : G.WF) {T : ℕ} (alg : OnlineAlg G.Pub T A)
    (halg : alg.WF) (τ κ Δ : ℝ) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hΔ : 0 < Δ)
    (hh : ∀ P : ℕ, sizeNorm (Ω.projLe P) (purOp G alg) ≤ τ + κ * Real.sqrt (P / Δ))
    (r : ℕ) (hr1 : 1 ≤ r) (ψ : (Ω.space.F × A) × Aux → ℂ) (hψ : normSq ψ = 1) :
    |(star (ublk Ω r 0 ψ) ⬝ᵥ (tensorId Aux (purOp G alg) *ᵥ ublk Ω r 0 ψ)).re| ≤
      2 * τ * normSq (ublk Ω r 0 ψ) + 6 * κ * (Real.sqrt (Nat.clog 2 r) *
        Real.sqrt (2 * (∑ j ∈ Finset.range (Ω.dom + 1), (j : ℝ) * normSq (comp j ψ)) / Δ)) := by
  set X := tensorId Aux (purOp G alg) with hXdef
  have hXH : X.IsHermitian := tensorId_isHermitian' _ (purOp_herm' G hG alg halg)
  set N := Ω.dom with hN
  set S := Finset.range (N + 1) with hS
  set L := ∑ j ∈ S, (j : ℝ) * normSq (comp j ψ) with hL
  set c := Nat.clog 2 r with hc
  set q := max 1 ⌈Δ * τ ^ 2 / κ ^ 2⌉₊ with hq
  have hq1 : 1 ≤ q := le_max_left _ _
  set B0 := S.filter (fun j => j / r = 0) with hB0
  have hB0r : ∀ j ∈ B0, j < r := by
    intro j hj
    simp only [hB0, Finset.mem_filter] at hj
    by_contra h'
    have : 0 < j / r := Nat.div_pos (by omega) (by omega)
    omega
  set lv : ℕ → Finset ℕ := fun l => B0.filter (fun j => lev q j = l) with hlv
  set ϕ : ℕ → (Ω.space.F × A) × Aux → ℂ := fun l => csum (lv l) ψ with hϕ
  have hu0 : ublk Ω r 0 ψ = ∑ l ∈ Finset.range (c + 1), ϕ l := by
    rw [ublk_eq_csum]
    simp only [hϕ, hlv, csum]
    rw [Finset.sum_fiberwise_of_maps_to (g := lev q)]
    intro j hj
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (lev_le_clog hq1 (hB0r j hj))
  -- orthogonality and norms of levels
  have hϕorth : ∀ i k, i ≠ k → star (ϕ i) ⬝ᵥ ϕ k = 0 := by
    intro i k hik
    apply csum_orth
    intro j hj j' hj' hjj
    simp only [hlv, Finset.mem_filter] at hj hj'
    exact hik (by rw [← hj.2, ← hj'.2, hjj])
  have hnormsum : ∀ t : Finset ℕ, normSq (∑ l ∈ t, ϕ l) = ∑ l ∈ t, normSq (ϕ l) := by
    intro t
    rw [normSq_re_dot, dot_orth_sum _ _ (fun i _ k _ hik => hϕorth i k hik), Complex.re_sum]
    apply Finset.sum_congr rfl; intro l _; rw [normSq_re_dot]
  have hu0le : normSq (ublk Ω r 0 ψ) ≤ 1 := by
    rw [← hψ, ublk_eq_csum]
    exact csum_normSq_le _ (Finset.filter_subset _ _) ψ
  have hpartial : ∀ l, l ≤ c + 1 → normSq (∑ i ∈ Finset.range l, ϕ i) ≤ 1 := by
    intro l hl
    rw [hnormsum]
    calc ∑ i ∈ Finset.range l, normSq (ϕ i) ≤ ∑ i ∈ Finset.range (c + 1), normSq (ϕ i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl)
            (fun i _ _ => normSq_nonneg' _)
      _ = normSq (ublk Ω r 0 ψ) := by rw [hu0, hnormsum]
      _ ≤ 1 := hu0le
  have hnrm_le : ∀ v : (Ω.space.F × A) × Aux → ℂ, normSq v ≤ 1 → nrm v ≤ 1 := by
    intro v hv
    have h1 := nrm_sq v
    nlinarith [nrm_nonneg v]
  have hϕle : ∀ l, l < c + 1 → normSq (ϕ l) ≤ 1 := by
    intro l hl
    have h1 := hpartial (c + 1) le_rfl
    rw [hnormsum] at h1
    have h2 : normSq (ϕ l) ≤ ∑ i ∈ Finset.range (c + 1), normSq (ϕ i) :=
      Finset.single_le_sum (f := fun i => normSq (ϕ i)) (fun i _ => normSq_nonneg' _)
        (Finset.mem_range.mpr hl)
    linarith
  -- levels live in size-restricted spaces
  have hϕL : ∀ l, InL2 Ω (2 ^ l * q - 1) (ϕ l) := by
    intro l
    apply csum_InL2
    intro j hj
    simp only [hlv, Finset.mem_filter] at hj
    have := lev_upper (j := j) hq1
    rw [hj.2] at this
    omega
  have hAL : ∀ l, InL2 Ω (2 ^ l * q - 1) (∑ i ∈ Finset.range l, ϕ i) := by
    intro l
    apply InL2_sum; intro i hi
    simp only [Finset.mem_range] at hi
    apply (hϕL i).mono
    have : 2 ^ i * q ≤ 2 ^ l * q := Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by norm_num) hi.le)
    omega
  -- the triangular expansion
  have htri := tri_identity X hXH ϕ (c + 1)
  rw [← hu0, Finset.sum_range_succ'] at htri
  simp only [Finset.range_zero, Finset.sum_empty, star_zero, zero_dotProduct, Complex.zero_re,
    mul_zero, add_zero] at htri
  -- level 0
  have h0 : |(star (ϕ 0) ⬝ᵥ (X *ᵥ ϕ 0)).re| ≤ 2 * τ * normSq (ublk Ω r 0 ψ) := by
    have hL0 : InL2 Ω (q - 1) (ϕ 0) := by have := hϕL 0; simpa using this
    have h1 := offdiag_le G alg (q - 1) (ϕ 0) (ϕ 0) hL0 hL0
    have h2 := hh (q - 1)
    have h3 := thr_hi τ κ Δ hτ hκ hΔ (q - 1) (by omega)
    have h4 : normSq (ϕ 0) ≤ normSq (ublk Ω r 0 ψ) := by
      simp only [hϕ]
      rw [ublk_eq_csum, csum_normSq, csum_normSq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun j _ _ => normSq_nonneg' _)
    calc _ ≤ ‖star (ϕ 0) ⬝ᵥ (X *ᵥ ϕ 0)‖ := Complex.abs_re_le_norm _
      _ ≤ sizeNorm (Ω.projLe (q - 1)) (purOp G alg) * nrm (ϕ 0) * nrm (ϕ 0) := h1
      _ = sizeNorm (Ω.projLe (q - 1)) (purOp G alg) * normSq (ϕ 0) := by
          rw [← nrm_sq]; ring
      _ ≤ (2 * τ) * normSq (ϕ 0) := by
          apply mul_le_mul_of_nonneg_right _ (normSq_nonneg' _)
          linarith
      _ ≤ 2 * τ * normSq (ublk Ω r 0 ψ) := mul_le_mul_of_nonneg_left h4 (by linarith)
  -- higher levels
  set Qr : ℕ → ℝ := fun l => (((2 ^ (l + 1) * q - 1 : ℕ) : ℝ)) / Δ with hQr
  have hlevel : ∀ l, l < c → |(star (ϕ (l + 1)) ⬝ᵥ (X *ᵥ ϕ (l + 1))).re +
      2 * (star (∑ i ∈ Finset.range (l + 1), ϕ i) ⬝ᵥ (X *ᵥ ϕ (l + 1))).re| ≤
      6 * κ * (Real.sqrt (Qr l) * nrm (ϕ (l + 1))) := by
    intro l hl
    set P := 2 ^ (l + 1) * q - 1 with hP
    have hPq : q ≤ P := by
      have : 2 * q ≤ 2 ^ (l + 1) * q :=
        Nat.mul_le_mul_right q (by calc 2 = 2 ^ 1 := by norm_num
                                       _ ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have hs : sizeNorm (Ω.projLe P) (purOp G alg) ≤ 2 * κ * Real.sqrt (Qr l) := by
      have h1 := hh P
      have h2 := thr_lo τ κ Δ hτ hκ hΔ P hPq
      simp only [hQr]
      linarith
    have hn1 : nrm (ϕ (l + 1)) ≤ 1 := hnrm_le _ (hϕle (l + 1) (by omega))
    have hnA : nrm (∑ i ∈ Finset.range (l + 1), ϕ i) ≤ 1 := hnrm_le _ (hpartial (l + 1) (by omega))
    have hn0 := nrm_nonneg (ϕ (l + 1))
    have hnA0 := nrm_nonneg (∑ i ∈ Finset.range (l + 1), ϕ i)
    have e1 := offdiag_le G alg P (ϕ (l + 1)) (ϕ (l + 1)) (hϕL (l + 1)) (hϕL (l + 1))
    have e2 := offdiag_le G alg P (∑ i ∈ Finset.range (l + 1), ϕ i) (ϕ (l + 1)) (hAL (l + 1))
      (hϕL (l + 1))
    have hsq0 : 0 ≤ Real.sqrt (Qr l) := Real.sqrt_nonneg _
    have hsn : 0 ≤ sizeNorm (Ω.projLe P) (purOp G alg) := opNorm_nonneg' _
    calc _ ≤ |(star (ϕ (l + 1)) ⬝ᵥ (X *ᵥ ϕ (l + 1))).re| +
          |2 * (star (∑ i ∈ Finset.range (l + 1), ϕ i) ⬝ᵥ (X *ᵥ ϕ (l + 1))).re| := abs_add_le _ _
      _ ≤ ‖star (ϕ (l + 1)) ⬝ᵥ (X *ᵥ ϕ (l + 1))‖ +
          2 * ‖star (∑ i ∈ Finset.range (l + 1), ϕ i) ⬝ᵥ (X *ᵥ ϕ (l + 1))‖ := by
          rw [abs_mul, abs_two]
          have := Complex.abs_re_le_norm (star (ϕ (l + 1)) ⬝ᵥ (X *ᵥ ϕ (l + 1)))
          have := Complex.abs_re_le_norm
            (star (∑ i ∈ Finset.range (l + 1), ϕ i) ⬝ᵥ (X *ᵥ ϕ (l + 1)))
          linarith
      _ ≤ sizeNorm (Ω.projLe P) (purOp G alg) * nrm (ϕ (l + 1)) * nrm (ϕ (l + 1)) +
          2 * (sizeNorm (Ω.projLe P) (purOp G alg) * nrm (∑ i ∈ Finset.range (l + 1), ϕ i) *
            nrm (ϕ (l + 1))) := by linarith
      _ ≤ sizeNorm (Ω.projLe P) (purOp G alg) * 3 * nrm (ϕ (l + 1)) := by
          have h1 : nrm (ϕ (l + 1)) * nrm (ϕ (l + 1)) ≤ nrm (ϕ (l + 1)) := by nlinarith
          have h2 : nrm (∑ i ∈ Finset.range (l + 1), ϕ i) * nrm (ϕ (l + 1)) ≤ nrm (ϕ (l + 1)) := by
            nlinarith
          nlinarith
      _ ≤ (2 * κ * Real.sqrt (Qr l)) * 3 * nrm (ϕ (l + 1)) := by
          apply mul_le_mul_of_nonneg_right _ hn0
          linarith
      _ = 6 * κ * (Real.sqrt (Qr l) * nrm (ϕ (l + 1))) := by ring
  -- the weighted sum of level norms
  have hQL : ∑ l ∈ Finset.range c, Qr l * nrm (ϕ (l + 1)) ^ 2 ≤ 2 * L / Δ := by
    have hstep : ∀ l, Qr l * nrm (ϕ (l + 1)) ^ 2 ≤
        ∑ j ∈ lv (l + 1), 2 * (j : ℝ) / Δ * normSq (comp j ψ) := by
      intro l
      rw [nrm_sq]
      simp only [hϕ]
      rw [csum_normSq, Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      have hj' := hj
      simp only [hlv, Finset.mem_filter] at hj'
      have hlo := lev_lower (j := j) hq1 (by rw [hj'.2]; omega)
      rw [hj'.2, Nat.add_sub_cancel] at hlo
      have h2 : 2 ^ (l + 1) * q - 1 ≤ 2 * j := by
        have : 2 ^ (l + 1) * q = 2 * (2 ^ l * q) := by ring
        omega
      have h3 : (((2 ^ (l + 1) * q - 1 : ℕ) : ℝ)) ≤ 2 * (j : ℝ) := by exact_mod_cast h2
      simp only [hQr]
      apply mul_le_mul_of_nonneg_right _ (normSq_nonneg' _)
      exact div_le_div_of_nonneg_right h3 hΔ.le
    have hmaps : ∀ j ∈ B0, lev q j ∈ Finset.range (c + 1) := by
      intro j hj
      simp only [Finset.mem_range]
      exact Nat.lt_succ_of_le (lev_le_clog hq1 (hB0r j hj))
    calc _ ≤ ∑ l ∈ Finset.range c, ∑ j ∈ lv (l + 1), 2 * (j : ℝ) / Δ * normSq (comp j ψ) :=
          Finset.sum_le_sum fun l _ => hstep l
      _ ≤ ∑ l ∈ Finset.range (c + 1), ∑ j ∈ lv l, 2 * (j : ℝ) / Δ * normSq (comp j ψ) := by
          rw [Finset.sum_range_succ' _ c]
          have : 0 ≤ ∑ j ∈ lv 0, 2 * (j : ℝ) / Δ * normSq (comp j ψ) :=
            Finset.sum_nonneg fun j _ =>
              mul_nonneg (div_nonneg (by positivity) hΔ.le) (normSq_nonneg' _)
          linarith
      _ = ∑ j ∈ B0, 2 * (j : ℝ) / Δ * normSq (comp j ψ) := sum_fib B0 (lev q) _ hmaps _
      _ ≤ ∑ j ∈ S, 2 * (j : ℝ) / Δ * normSq (comp j ψ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j _ _ => mul_nonneg (div_nonneg (by positivity) hΔ.le) (normSq_nonneg' _))
      _ = 2 * L / Δ := by
          rw [hL, Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro j _; ring
  have hcs := seqB c (fun l => nrm (ϕ (l + 1))) Qr
    (fun l => div_nonneg (Nat.cast_nonneg _) hΔ.le) (2 * L / Δ) hQL
  rw [htri]
  calc _ ≤ |∑ l ∈ Finset.range c, ((star (ϕ (l + 1)) ⬝ᵥ (X *ᵥ ϕ (l + 1))).re +
        2 * (star (∑ i ∈ Finset.range (l + 1), ϕ i) ⬝ᵥ (X *ᵥ ϕ (l + 1))).re)| +
        |(star (ϕ 0) ⬝ᵥ (X *ᵥ ϕ 0)).re| := abs_add_le _ _
    _ ≤ ∑ l ∈ Finset.range c, 6 * κ * (Real.sqrt (Qr l) * nrm (ϕ (l + 1))) +
        2 * τ * normSq (ublk Ω r 0 ψ) := by
        apply add_le_add _ h0
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
        exact hlevel l (Finset.mem_range.mp hl)
    _ ≤ 6 * κ * (Real.sqrt c * Real.sqrt (2 * L / Δ)) + 2 * τ * normSq (ublk Ω r 0 ψ) := by
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left hcs (by linarith : (0 : ℝ) ≤ 6 * κ)
        linarith
    _ = _ := by ring

end FD

end CX

namespace CX

section FE

variable {Ω : BaseModel} {A Aux : Type} [Fintype A] [DecidableEq A] [Fintype Aux] [DecidableEq Aux]

lemma constA (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Real.sqrt 2 * t * (3 + 6 * Real.sqrt c) ≤ 12 * (Real.sqrt (1 + c) * t) := by
  set sc := Real.sqrt c with hsc
  have hsc0 : 0 ≤ sc := Real.sqrt_nonneg _
  have hsc2 : sc ^ 2 = c := Real.sq_sqrt hc
  have h1 : Real.sqrt 2 * (3 + 6 * sc) = Real.sqrt (2 * (3 + 6 * sc) ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have h2 : 12 * Real.sqrt (1 + c) = Real.sqrt (144 * (1 + c)) := by
    rw [Real.sqrt_mul (by norm_num), show (144 : ℝ) = 12 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt 2 * (3 + 6 * sc) ≤ 12 * Real.sqrt (1 + c) := by
    rw [h1, h2]
    apply Real.sqrt_le_sqrt
    rw [← hsc2]
    nlinarith [sq_nonneg (sc - 1 / 2)]
  calc Real.sqrt 2 * t * (3 + 6 * sc) = (Real.sqrt 2 * (3 + 6 * sc)) * t := by ring
    _ ≤ (12 * Real.sqrt (1 + c)) * t := mul_le_mul_of_nonneg_right h3 ht
    _ = 12 * (Real.sqrt (1 + c) * t) := by ring

lemma mainA2 (G : Game Ω.space) (hG : G.WF) {T : ℕ} (alg : OnlineAlg G.Pub T A)
    (halg : alg.WF) (τ κ Δ : ℝ) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hΔ : 0 < Δ)
    (hh : ∀ P : ℕ, sizeNorm (Ω.projLe P) (purOp G alg) ≤ τ + κ * Real.sqrt (P / Δ))
    (r : ℕ) (hr1 : 1 ≤ r) (hGr : G.r T ≤ r) (ψ : (Ω.space.F × A) × Aux → ℂ)
    (hψ : normSq ψ = 1) :
    ‖expect (tensorId Aux (purOp G alg)) ψ‖ ≤
      4 * τ + 12 * κ * Real.sqrt ((expect (tensorId Aux (tensorId A Ω.Lam)) ψ).re /
        (Δ / (1 + (Nat.clog 2 r : ℝ)))) := by
  set X := tensorId Aux (purOp G alg) with hXdef
  have hXH : X.IsHermitian := tensorId_isHermitian' _ (purOp_herm' G hG alg halg)
  set L := ∑ j ∈ Finset.range (Ω.dom + 1), (j : ℝ) * normSq (comp j ψ) with hL
  have hLv : (expect (tensorId Aux (tensorId A Ω.Lam)) ψ).re = L := Lam_re ψ
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (normSq_nonneg' _)
  rw [hLv]
  set c : ℝ := (Nat.clog 2 r : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hA := partA G hG alg halg τ κ Δ hτ hκ hΔ hh r hr1 hGr ψ hψ
  have hB := partB G hG alg halg τ κ Δ hτ hκ hΔ hh r hr1 ψ hψ
  set n0 := normSq (ublk Ω r 0 ψ) with hn0
  have hn00 : 0 ≤ n0 := normSq_nonneg' _
  have hn01 : n0 ≤ 1 := by
    rw [hn0, ← hψ, ublk_eq_csum]
    exact csum_normSq_le _ (Finset.filter_subset _ _) ψ
  have hreal : ‖expect X ψ‖ = |(star ψ ⬝ᵥ (X *ᵥ ψ)).re| := by
    have him := herm_im_zero X hXH ψ
    have hz : expect X ψ = (((star ψ ⬝ᵥ (X *ᵥ ψ)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [expect]
      · simp only [expect, Complex.ofReal_im]; exact him
    rw [hz, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal]
  set t := Real.sqrt (L / Δ) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have e1 : Real.sqrt (2 * L / Δ) = Real.sqrt 2 * t := by
    rw [ht, ← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have e2 : Real.sqrt (L / (Δ / (1 + c))) = Real.sqrt (1 + c) * t := by
    rw [ht, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  rw [e1] at hA hB
  rw [e2]
  have hcst := constA c t hc0 ht0
  have htri : |(star ψ ⬝ᵥ (X *ᵥ ψ)).re| ≤
      |(star ψ ⬝ᵥ (X *ᵥ ψ)).re - (star (ublk Ω r 0 ψ) ⬝ᵥ (X *ᵥ ublk Ω r 0 ψ)).re| +
      |(star (ublk Ω r 0 ψ) ⬝ᵥ (X *ᵥ ublk Ω r 0 ψ)).re| := by
    have := abs_add_le ((star ψ ⬝ᵥ (X *ᵥ ψ)).re -
      (star (ublk Ω r 0 ψ) ⬝ᵥ (X *ᵥ ublk Ω r 0 ψ)).re)
      ((star (ublk Ω r 0 ψ) ⬝ᵥ (X *ᵥ ublk Ω r 0 ψ)).re)
    rwa [sub_add_cancel] at this
  have hsc : Real.sqrt c * (Real.sqrt 2 * t) = Real.sqrt 2 * t * Real.sqrt c := by ring
  rw [hsc] at hB
  have hτn : (3 - n0) * τ + 2 * τ * n0 ≤ 4 * τ := by nlinarith
  have hκt : 3 * κ * (Real.sqrt 2 * t) + 6 * κ * (Real.sqrt 2 * t * Real.sqrt c) ≤
      12 * κ * (Real.sqrt (1 + c) * t) := by
    have : 3 * κ * (Real.sqrt 2 * t) + 6 * κ * (Real.sqrt 2 * t * Real.sqrt c) =
        κ * (Real.sqrt 2 * t * (3 + 6 * Real.sqrt c)) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hcst hκ.le
    linarith
  linarith

end FE

end CX

/-- Lemma A.2 (arXiv:2609.37467v1, p. 33). -/
theorem solution (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (hd : G.kind = .decision)
    (T : ℕ) (τ κ Δ : ℝ) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hΔ : 0 < Δ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (alg : OnlineAlg G.Pub T A), alg.WF →
      ∀ P : ℕ, sizeNorm (Ω.projLe P) (purOp G alg) ≤ τ + κ * Real.sqrt (P / Δ)) :
    IsDiffuse Ω G T (1 / 2) (Δ / (1 + (Nat.clog 2 (max 1 (G.r T)) : ℝ)))
      (4 * τ) (12 * κ) := by
  have hr1 : 1 ≤ max 1 (G.r T) := le_max_left _ _
  have hGr : G.r T ≤ max 1 (G.r T) := le_max_right _ _
  refine ⟨by norm_num, by norm_num, by positivity, by positivity, by positivity, ?_⟩
  intro A _ _ alg halg Aux _ _ ψ hψ
  rw [← Real.sqrt_eq_rpow]
  exact CX.mainA2 G hG alg halg τ κ Δ hτ hκ hΔ (h A alg halg) (max 1 (G.r T)) hr1 hGr ψ hψ
