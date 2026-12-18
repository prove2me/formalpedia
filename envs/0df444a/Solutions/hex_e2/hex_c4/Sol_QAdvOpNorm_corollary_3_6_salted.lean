-- Prove2me | solution 1 for QAdvOpNorm.corollary_3_6_salted
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:11:43.326034+00:00
-- url     : https://prove2.me/submissions/8417f49c-d734-4113-a4e7-8b2a9833da18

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
namespace CY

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

/-- an abstract database hierarchy: monotone, and a phase query raises it by one -/
structure Hier (Ωs : OracleSpace) where
  L : ℕ → Submodule ℂ (EuclideanSpace ℂ Ωs.F)
  mono : ∀ {P Q : ℕ}, P ≤ Q → L P ≤ L Q
  phase : ∀ (q : Ωs.X × Fin Ωs.m) (P : ℕ) (f : EuclideanSpace ℂ Ωs.F), f ∈ L P →
    (toLp 2 (fun H => Ωs.phase H q * ofLp f H) : EuclideanSpace ℂ Ωs.F) ∈ L (P + 1)

variable {Ωs : OracleSpace} (hh : Hier Ωs)

def InH (P : ℕ) {Z : Type} (v : Ωs.F × Z → ℂ) : Prop :=
  ∀ z, (toLp 2 fun H => v (H, z)) ∈ hh.L P

lemma inH_iff (P : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] (v : Ωs.F × Z → ℂ) :
    tensorId Z (projMat (hh.L P)) *ᵥ v = v ↔ InH hh P v := by
  constructor
  · intro h z
    have hz : projMat (hh.L P) *ᵥ (fun H => v (H, z)) = fun H => v (H, z) := by
      funext H
      have := congrFun h (H, z)
      rw [tensorId_mulVec_apply] at this
      exact this
    rw [projMat_mulVec] at hz
    rw [← Submodule.starProjection_eq_self_iff]
    apply_fun toLp 2 at hz
    simpa using hz
  · intro h
    funext p
    rw [tensorId_mulVec_apply, projMat_mulVec, Submodule.starProjection_eq_self_iff.mpr (h p.2)]

variable {hh}

lemma InH.mono {P Q : ℕ} {Z : Type} {v : Ωs.F × Z → ℂ} (hv : InH hh P v) (h : P ≤ Q) :
    InH hh Q v := fun z => hh.mono h (hv z)

variable (hh)

def act {F Z1 Z2 : Type} [Fintype Z2] (X : F → Matrix Z1 Z2 ℂ) (v : F × Z2 → ℂ) :
    F × Z1 → ℂ :=
  fun p => ∑ z, X p.1 p.2 z * v (p.1, z)

def RaiseH (k : ℕ) {Z1 Z2 : Type} [Fintype Z2] (X : Ωs.F → Matrix Z1 Z2 ℂ) : Prop :=
  ∀ P (v : Ωs.F × Z2 → ℂ), InH hh P v → InH hh (P + k) (act X v)

variable {hh}

lemma RaiseH.mono {k k' : ℕ} {Z1 Z2 : Type} [Fintype Z2] {X : Ωs.F → Matrix Z1 Z2 ℂ}
    (hX : RaiseH hh k X) (h : k ≤ k') : RaiseH hh k' X :=
  fun P v hv => (hX P v hv).mono (by omega)

lemma act_mul {F Z1 Z2 Z3 : Type} [Fintype Z2] [Fintype Z3]
    (X : F → Matrix Z1 Z2 ℂ) (Y : F → Matrix Z2 Z3 ℂ) (v : F × Z3 → ℂ) :
    act (fun H => X H * Y H) v = act X (act Y v) := by
  funext p
  simp only [act, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _; apply Finset.sum_congr rfl; intro y _; ring

lemma RaiseH.mul {a b : ℕ} {Z1 Z2 Z3 : Type} [Fintype Z2] [Fintype Z3]
    {X : Ωs.F → Matrix Z1 Z2 ℂ} {Y : Ωs.F → Matrix Z2 Z3 ℂ}
    (hX : RaiseH hh a X) (hY : RaiseH hh b Y) : RaiseH hh (a + b) (fun H => X H * Y H) := by
  intro P v hv
  rw [act_mul]
  have := hX _ _ (hY P v hv)
  rwa [show P + b + a = P + (a + b) by omega] at this

lemma toLp_sum_smul {F Z : Type} [Fintype F] [Fintype Z] (c : Z → ℂ) (f : Z → F → ℂ) :
    (toLp 2 (fun H => ∑ z, c z * f z H) : EuclideanSpace ℂ F) =
      ∑ z, c z • (toLp 2 (f z) : EuclideanSpace ℂ F) := by
  ext H
  simp [Finset.sum_apply]

lemma inH_sum_smul {P : ℕ} {Z1 Z2 : Type} [Fintype Z2]
    (c : Z1 → Z2 → ℂ) (v : Ωs.F × Z2 → ℂ) (hv : InH hh P v) :
    InH hh P (fun p : Ωs.F × Z1 => ∑ z, c p.2 z * v (p.1, z)) := by
  intro z1
  rw [toLp_sum_smul (fun z => c z1 z) (fun z H => v (H, z))]
  exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hv z)

lemma inH_lin {P : ℕ} {Z : Type} (c d : ℂ) (v w : Ωs.F × Z → ℂ)
    (hv : InH hh P v) (hw : InH hh P w) : InH hh P (fun p => c * v p + d * w p) := by
  intro z
  have : (toLp 2 fun H => c * v (H, z) + d * w (H, z) : EuclideanSpace ℂ Ωs.F) =
      c • (toLp 2 fun H => v (H, z)) + d • (toLp 2 fun H => w (H, z)) := by
    ext H; simp
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hv z)) (Submodule.smul_mem _ _ (hw z))

lemma RaiseH.const {Z1 Z2 : Type} [Fintype Z2] (U : Matrix Z1 Z2 ℂ) :
    RaiseH hh 0 (fun _ => U) := by
  intro P v hv
  exact inH_sum_smul (fun z1 z2 => U z1 z2) v hv

lemma act_phaseOp {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ωs.X × Fin Ωs.m) (v : Ωs.F × Z → ℂ) (p : Ωs.F × Z) :
    act (fun H => Ωs.phaseOp q H) v p = Ωs.phase p.1 (q p.2) * v p := by
  simp [act, OracleSpace.phaseOp, diagonal_apply]

lemma RaiseH.phase {Z : Type} [Fintype Z] [DecidableEq Z] (q : Z → Ωs.X × Fin Ωs.m) :
    RaiseH hh 1 (fun H => Ωs.phaseOp q H) := by
  intro P v hv z
  have := hh.phase (q z) P _ (hv z)
  simp only [act_phaseOp]
  simpa using this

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

lemma RaiseH.phase_adj {Z : Type} [Fintype Z] [DecidableEq Z] (q : Z → Ωs.X × Fin Ωs.m) :
    RaiseH hh 1 (fun H => (Ωs.phaseOp q H)ᴴ) := by
  have : (fun H => (Ωs.phaseOp q H)ᴴ) =
      fun H => Ωs.phaseOp (fun z => ((q z).1, -(q z).2)) H := by
    funext H; exact phaseOp_conjTranspose q H
  rw [this]
  exact RaiseH.phase _

variable (hh)

def GoodH (k : ℕ) {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    (X : Ωs.F → Matrix Z1 Z2 ℂ) : Prop :=
  RaiseH hh k X ∧ RaiseH hh k (fun H => (X H)ᴴ)

variable {hh}

lemma GoodH.mono {k k' : ℕ} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    {X : Ωs.F → Matrix Z1 Z2 ℂ} (hX : GoodH hh k X) (h : k ≤ k') : GoodH hh k' X :=
  ⟨hX.1.mono h, hX.2.mono h⟩

lemma GoodH.mul {a b : ℕ} {Z1 Z2 Z3 : Type} [Fintype Z1] [Fintype Z2]
    [Fintype Z3] {X : Ωs.F → Matrix Z1 Z2 ℂ} {Y : Ωs.F → Matrix Z2 Z3 ℂ}
    (hX : GoodH hh a X) (hY : GoodH hh b Y) : GoodH hh (a + b) (fun H => X H * Y H) := by
  refine ⟨hX.1.mul hY.1, ?_⟩
  have := hY.2.mul hX.2
  simp only [conjTranspose_mul]
  exact this.mono (by omega)

lemma GoodH.adj {k : ℕ} {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    {X : Ωs.F → Matrix Z1 Z2 ℂ} (hX : GoodH hh k X) : GoodH hh k (fun H => (X H)ᴴ) := by
  refine ⟨hX.2, ?_⟩
  simp only [conjTranspose_conjTranspose]
  exact hX.1

lemma GoodH.const {Z1 Z2 : Type} [Fintype Z1] [Fintype Z2]
    (U : Matrix Z1 Z2 ℂ) : GoodH hh 0 (fun _ => U) := ⟨RaiseH.const U, RaiseH.const Uᴴ⟩

lemma GoodH.phase {Z : Type} [Fintype Z] [DecidableEq Z]
    (q : Z → Ωs.X × Fin Ωs.m) : GoodH hh 1 (fun H => Ωs.phaseOp q H) :=
  ⟨RaiseH.phase q, RaiseH.phase_adj q⟩

lemma good_runTo {Z : Type} [Fintype Z] [DecidableEq Z] {t : ℕ}
    (c : QCirc Ωs Z t) (k : ℕ) : GoodH hh k (fun H => c.runTo H k) := by
  induction k with
  | zero => exact GoodH.const (c.U 0)
  | succ k ih =>
    have := ((GoodH.const (hh := hh) (c.U (k+1))).mul (GoodH.phase (hh := hh) (c.q k))).mul ih
    exact this.mono (by omega)

end CY

namespace CY

section Lifts

variable {Ωs : OracleSpace} {hh : Hier Ωs} (G : Game Ωs) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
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

lemma act_blk (B : Ωs.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (v : Ωs.F × Full G alg → ℂ) (H : Ωs.F) (a : A) (w : alg.W) (cp : G.C × G.Pub) :
    act (fun H => blk G alg (B H)) v (H, (a, w, cp)) =
      act (fun H => B H (a, w)) (fun q : Ωs.F × (G.C × G.Pub) => v (q.1, (a, w, q.2)))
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

lemma raise_blk {k : ℕ} (B : Ωs.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (hB : ∀ aw, RaiseH hh k (fun H => B H aw)) : RaiseH hh k (fun H => blk G alg (B H)) := by
  intro P v hv z
  obtain ⟨a, w, cp⟩ := z
  have hsub : InH hh P (fun q : Ωs.F × (G.C × G.Pub) => v (q.1, (a, w, q.2))) :=
    fun cp => hv (a, w, cp)
  have := hB (a, w) P _ hsub cp
  simpa only [act_blk] using this

lemma good_blk {k : ℕ} (B : Ωs.F → A × alg.W → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)
    (hB : ∀ aw, GoodH hh k (fun H => B H aw)) : GoodH hh k (fun H => blk G alg (B H)) := by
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

lemma good_liftG {k : ℕ} {X : Ωs.F → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (hX : GoodH hh k X) : GoodH hh k (fun H => QAdvOpNorm.liftG G alg (X H)) :=
  good_blk G alg (fun H _ => X H) (fun _ => hX)

lemma good_liftCtrl {k : ℕ} {X : Ωs.F → Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ}
    (hX : GoodH hh k X) (b : A × alg.W → Bool) :
    GoodH hh k (fun H => QAdvOpNorm.liftCtrl G alg (X H) b) := by
  simp only [liftCtrl_eq_blk]
  refine good_blk G alg (fun H aw => if b aw then X H else 1) (fun aw => ?_)
  by_cases hb : b aw = true
  · simp only [hb, if_true]; exact hX
  · simp only [hb]; exact (GoodH.const (hh := hh) (1 : Matrix (G.C × G.Pub) (G.C × G.Pub) ℂ)).mono
      (Nat.zero_le _)

lemma good_advRunTo (k : ℕ) : GoodH hh k (fun H => QAdvOpNorm.advRunTo G alg H k) := by
  induction k with
  | zero => exact GoodH.const _
  | succ k ih =>
    have h1 : GoodH hh 1 (fun H => QAdvOpNorm.liftCtrl G alg (G.iface.run H) (alg.ctrl k)) :=
      good_liftCtrl G alg (good_runTo (hh := hh) G.iface 1) (alg.ctrl k)
    have := ((GoodH.const (hh := hh) (liftA G alg (alg.U (k+1)))).mul h1).mul ih
    exact this.mono (by omega)

lemma good_jointU : GoodH hh (G.TV + alg.t + G.TS) (fun H => QAdvOpNorm.jointU G alg H) := by
  have h1 : GoodH hh G.TV (fun H => QAdvOpNorm.liftG G alg (G.verify.run H)) :=
    good_liftG G alg (good_runTo (hh := hh) G.verify G.TV)
  have h2 := good_advRunTo (hh := hh) G alg alg.t
  have h3 : GoodH hh G.TS (fun H => QAdvOpNorm.liftG G alg (G.sample.run H)) :=
    good_liftG G alg (good_runTo (hh := hh) G.sample G.TS)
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

lemma pulledOp_eq (H : Ωs.F) (Pr : Matrix (Full G alg) (Full G alg) ℂ) :
    pulledOp G alg H Pr =
      (Jmat G alg)ᴴ * ((QAdvOpNorm.jointU G alg H)ᴴ * Pr * QAdvOpNorm.jointU G alg H) *
        Jmat G alg := by
  ext a a'
  rw [pulled_general]
  rfl

lemma raise_pulledOp (Pr : Matrix (Full G alg) (Full G alg) ℂ) :
    RaiseH hh (2 * (G.TS + alg.t + G.TV)) (fun H => pulledOp G alg H Pr) := by
  have hJ := good_jointU (hh := hh) G alg
  have h := (((GoodH.const (hh := hh) (Jmat G alg)ᴴ).mul ((hJ.adj.mul (GoodH.const Pr)).mul hJ)).mul
    (GoodH.const (Jmat G alg))).1
  have heq : (fun H => pulledOp G alg H Pr) = fun H => (Jmat G alg)ᴴ *
      ((QAdvOpNorm.jointU G alg H)ᴴ * Pr * QAdvOpNorm.jointU G alg H) * Jmat G alg := by
    funext H; exact pulledOp_eq G alg H Pr
  rw [heq]
  exact h.mono (by omega)

lemma raise_gameOp : RaiseH hh (2 * (G.TS + alg.t + G.TV)) (fun H => gameOp G alg H) := by
  have h1 := raise_pulledOp (hh := hh) G alg (accProj G alg)
  have h2 := raise_pulledOp (hh := hh) G alg (rejProj G alg)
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
    exact inH_lin _ _ _ _ e1 e2

lemma purOp_mulVec (v : Ωs.F × A → ℂ) :
    purOp G alg *ᵥ v = act (fun H => gameOp G alg H) v := by
  funext p
  simp only [mulVec, dotProduct, purOp, act, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb; apply Finset.sum_eq_zero; intro a _; simp [Ne.symm hb]
  · simp

lemma purOp_InL (P : ℕ) (v : Ωs.F × A → ℂ) (hv : InH hh P v) :
    InH hh (P + G.r T) (purOp G alg *ᵥ v) := by
  rw [purOp_mulVec]
  refine (raise_gameOp (hh := hh) G alg P v hv).mono ?_
  have := alg.ht
  simp only [Game.r]; omega

end Lifts

end CY

namespace CY

lemma fix_iff {F : Type} [Fintype F] [DecidableEq F] (K : Submodule ℂ (EuclideanSpace ℂ F))
    {Z : Type} [Fintype Z] [DecidableEq Z] (v : F × Z → ℂ) :
    tensorId Z (projMat K) *ᵥ v = v ↔ ∀ z, (toLp 2 fun H => v (H, z)) ∈ K := by
  constructor
  · intro h z
    have hz : projMat K *ᵥ (fun H => v (H, z)) = fun H => v (H, z) := by
      funext H
      have := congrFun h (H, z)
      rw [tensorId_mulVec_apply] at this
      exact this
    rw [projMat_mulVec] at hz
    rw [← Submodule.starProjection_eq_self_iff]
    apply_fun toLp 2 at hz
    simpa using hz
  · intro h
    funext p
    rw [tensorId_mulVec_apply, projMat_mulVec, Submodule.starProjection_eq_self_iff.mpr (h p.2)]

lemma baseL_mono (Ω : BaseModel) {P Q : ℕ} (h : P ≤ Q) : Ω.L P ≤ Ω.L Q := by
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

lemma baseL_phase (Ω : BaseModel) (q : Ω.space.X × Fin Ω.space.m) (P : ℕ)
    (f : EuclideanSpace ℂ Ω.space.F) (hf : f ∈ Ω.L P) :
    (toLp 2 (fun H => Ω.space.phase H q * ofLp f H) : EuclideanSpace ℂ Ω.space.F) ∈
      Ω.L (P + 1) := by
  set v : Ω.space.F × Unit → ℂ := fun p => ofLp f p.1
  have hv : tensorId Unit (projMat (Ω.L P)) *ᵥ v = v := (fix_iff _ v).mpr (fun _ => by simpa using hf)
  have key : tensorId Unit (projMat (Ω.L (P + 1))) *ᵥ (Ω.space.purPhaseOp (fun _ => q) *ᵥ v) =
      Ω.space.purPhaseOp (fun _ => q) *ᵥ v := by
    cases Ω with
    | qrom N M hN hM => exact fact_2_2 N M hN hM Unit (fun _ => q) P v hv
    | qrpm N hN => exact fact_2_4 N hN Unit (fun _ => q) P v hv
  have := (fix_iff _ _).mp key ()
  simpa [OracleSpace.purPhaseOp, mulVec_diagonal, v] using this

/-- the base database hierarchy -/
noncomputable def baseHier (Ω : BaseModel) : Hier Ω.space where
  L := Ω.L
  mono := baseL_mono Ω
  phase := baseL_phase Ω

/-! ### the salted hierarchy -/

lemma Dexact_le (Ω : BaseModel) (j : ℕ) : Ω.Dexact j ≤ Ω.L j := by
  unfold BaseModel.Dexact
  split_ifs with h
  · subst h; exact le_rfl
  · exact inf_le_left

lemma L_succ_eq (Ω : BaseModel) (m : ℕ) : Ω.L (m + 1) = Ω.L m ⊔ Ω.Dexact (m + 1) := by
  have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (baseL_mono Ω (Nat.le_succ m))
  unfold BaseModel.Dexact
  rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel, inf_comm]
  exact h.symm

lemma prodVec_update_apply {F : Type} [Fintype F] {K : ℕ} [DecidableEq (Fin K)]
    (v : Fin K → EuclideanSpace ℂ F) (s : Fin K) (w : EuclideanSpace ℂ F) (H : Fin K → F) :
    ofLp (prodVec (Function.update v s w)) H =
      ofLp w (H s) * ∏ t ∈ Finset.univ \ {s}, ofLp (v t) (H t) := by
  unfold prodVec
  rw [PiLp.toLp_apply]
  have : (fun t => ofLp (Function.update v s w t) (H t)) =
      Function.update (fun t => ofLp (v t) (H t)) s (ofLp w (H s)) := by
    funext t
    by_cases ht : t = s
    · subst ht; simp
    · simp [Function.update_of_ne ht]
  rw [this, Finset.prod_update_of_mem (Finset.mem_univ s)]

lemma prodVec_update_add {F : Type} [Fintype F] {K : ℕ} (v : Fin K → EuclideanSpace ℂ F)
    (s : Fin K) (a b : EuclideanSpace ℂ F) :
    prodVec (Function.update v s (a + b)) =
      prodVec (Function.update v s a) + prodVec (Function.update v s b) := by
  ext H
  simp only [PiLp.add_apply]
  rw [prodVec_update_apply, prodVec_update_apply, prodVec_update_apply]
  simp [add_mul]

lemma saltedL_mono (Ω : BaseModel) (K : ℕ) {P Q : ℕ} (h : P ≤ Q) :
    saltedL Ω K P ≤ saltedL Ω K Q := by
  apply Submodule.span_mono
  rintro w ⟨j, v, hj, hv, rfl⟩
  exact ⟨j, v, le_trans hj h, hv, rfl⟩

lemma update_mem_saltedL (Ω : BaseModel) (K : ℕ) (j : Fin K → ℕ)
    (v : Fin K → EuclideanSpace ℂ Ω.space.F) (hv : ∀ t, v t ∈ Ω.Dexact (j t)) (s : Fin K) :
    ∀ m (w : EuclideanSpace ℂ Ω.space.F), w ∈ Ω.L m →
      prodVec (Function.update v s w) ∈ saltedL Ω K (∑ t, Function.update j s m t) := by
  intro m
  induction m with
  | zero =>
    intro w hw
    apply Submodule.subset_span
    refine ⟨Function.update j s 0, Function.update v s w, le_rfl, ?_, rfl⟩
    intro t
    by_cases ht : t = s
    · subst ht
      simp only [Function.update_self]
      unfold BaseModel.Dexact; simpa using hw
    · simp only [Function.update_of_ne ht]; exact hv t
  | succ m ih =>
    intro w hw
    rw [L_succ_eq] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
    rw [prodVec_update_add]
    refine Submodule.add_mem _ ?_ ?_
    · refine saltedL_mono Ω K ?_ (ih a ha)
      apply Finset.sum_le_sum; intro t _
      by_cases ht : t = s
      · subst ht; simp
      · simp [Function.update_of_ne ht]
    · apply Submodule.subset_span
      refine ⟨Function.update j s (m + 1), Function.update v s b, le_rfl, ?_, rfl⟩
      intro t
      by_cases ht : t = s
      · subst ht; simpa using hb
      · simp only [Function.update_of_ne ht]; exact hv t

lemma sum_update_succ {K : ℕ} (j : Fin K → ℕ) (s : Fin K) :
    ∑ t, Function.update j s (j s + 1) t = ∑ t, j t + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ s), ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  rw [Finset.sdiff_singleton_eq_erase]
  ring

lemma saltedL_phase (Ω : BaseModel) (K : ℕ)
    (q : (Fin K × Ω.space.X) × Fin Ω.space.m) (P : ℕ)
    (f : EuclideanSpace ℂ (Fin K → Ω.space.F)) (hf : f ∈ saltedL Ω K P) :
    (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H q.1.1) (q.1.2, q.2) * ofLp f H) :
      EuclideanSpace ℂ (Fin K → Ω.space.F)) ∈ saltedL Ω K (P + 1) := by
  obtain ⟨⟨s, x⟩, u⟩ := q
  induction hf using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, v, hj, hv, rfl⟩ := hw
    set g : EuclideanSpace ℂ Ω.space.F :=
      toLp 2 (fun h => Ω.space.phase h (x, u) * ofLp (v s) h) with hg
    have hgL : g ∈ Ω.L (j s + 1) := baseL_phase Ω (x, u) (j s) (v s) (Dexact_le Ω _ (hv s))
    have h1 := update_mem_saltedL Ω K j v hv s (j s + 1) g hgL
    rw [sum_update_succ] at h1
    have h2 : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) *
        ofLp (prodVec v) H) : EuclideanSpace ℂ (Fin K → Ω.space.F)) =
        prodVec (Function.update v s g) := by
      ext H
      rw [prodVec_update_apply]
      simp only [PiLp.toLp_apply, hg]
      unfold prodVec
      rw [PiLp.toLp_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
        Finset.sdiff_singleton_eq_erase]
      ring
    rw [h2]
    exact saltedL_mono Ω K (by omega) h1
  | zero =>
    have : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) *
        ofLp (0 : EuclideanSpace ℂ (Fin K → Ω.space.F)) H) :
        EuclideanSpace ℂ (Fin K → Ω.space.F)) = 0 := by ext H; simp
    rw [this]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) * ofLp (a + b) H) :
        EuclideanSpace ℂ (Fin K → Ω.space.F)) =
        toLp 2 (fun H => Ω.space.phase (H s) (x, u) * ofLp a H) +
        toLp 2 (fun H => Ω.space.phase (H s) (x, u) * ofLp b H) := by
      ext H; simp [mul_add, Pi.add_apply]
    rw [this]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have : (toLp 2 (fun H : Fin K → Ω.space.F => Ω.space.phase (H s) (x, u) * ofLp (c • a) H) :
        EuclideanSpace ℂ (Fin K → Ω.space.F)) =
        c • toLp 2 (fun H => Ω.space.phase (H s) (x, u) * ofLp a H) := by
      ext H; simp; ring
    rw [this]; exact Submodule.smul_mem _ _ ha

/-- the salted database hierarchy -/
noncomputable def saltHier (Ω : BaseModel) (K : ℕ) (hK : 0 < K) :
    Hier (saltSpace Ω.space K hK) where
  L := saltedL Ω K
  mono := saltedL_mono Ω K
  phase := fun q P f hf => saltedL_phase Ω K q P f hf

end CY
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
namespace CY
section SaltId

variable {Ω : OracleSpace} (G : Game Ω) (K : ℕ) (hK : 0 < K) {T : ℕ} {A : Type} [Fintype A]
  [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A)

/-- salt-preserving matrices on `(Fin K × C) × SaltPub` -/
def SPc (X : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ) : Prop :=
  ∀ x y, x.1.1 ≠ y.1.1 → X x y = 0

/-- salt-preserving matrices on the joint register -/
def SPf (w : Fin K → ℂ) (X : Matrix (Full (saltedWith G K hK w) alg)
    (Full (saltedWith G K hK w) alg) ℂ) : Prop :=
  ∀ x y, x.2.2.1.1 ≠ y.2.2.1.1 → X x y = 0

variable {G K hK alg}

lemma SPc.mul {X Y : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ}
    (hX : SPc G K X) (hY : SPc G K Y) : SPc G K (X * Y) := by
  intro x y hxy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro k _
  by_cases hk : x.1.1 = k.1.1
  · rw [hY k y (by rw [← hk]; exact hxy), mul_zero]
  · rw [hX x k hk, zero_mul]

lemma SPc.diag (d : (Fin K × G.C) × SaltPub G K → ℂ) : SPc G K (diagonal d) := by
  intro x y hxy
  rw [diagonal_apply_ne]
  intro h; exact hxy (by rw [h])

lemma SPc.runTo {t : ℕ} (c : QCirc (saltSpace Ω K hK) ((Fin K × G.C) × SaltPub G K) t)
    (hU : ∀ i, SPc G K (c.U i)) (H : (saltSpace Ω K hK).F) (k : ℕ) : SPc G K (c.runTo H k) := by
  induction k with
  | zero => exact hU 0
  | succ k ih => exact ((hU (k+1)).mul (SPc.diag _)).mul ih

lemma SPc_saltLift {t : ℕ} (c : QCirc Ω (G.C × G.Pub) t) (i : ℕ) :
    SPc G K ((saltLiftCirc G K hK c).U i) := by
  intro x y hxy
  simp only [saltLiftCirc]
  rw [if_neg]; intro h; exact hxy h.1

lemma SPc_saltIface (i : ℕ) : SPc G K ((saltIface G K hK).U i) := by
  intro x y hxy
  simp only [saltIface]
  rw [if_neg]; intro h; exact hxy h.1

variable (w : Fin K → ℂ)

lemma SPf.mul {X Y : Matrix (Full (saltedWith G K hK w) alg) (Full (saltedWith G K hK w) alg) ℂ}
    (hX : SPf G K hK alg w X) (hY : SPf G K hK alg w Y) : SPf G K hK alg w (X * Y) := by
  intro x y hxy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro k _
  by_cases hk : x.2.2.1.1 = k.2.2.1.1
  · rw [hY k y (by rw [← hk]; exact hxy), mul_zero]
  · rw [hX x k hk, zero_mul]

lemma SPf_liftG (X : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ)
    (hX : SPc G K X) : SPf G K hK alg w (liftG (saltedWith G K hK w) alg X) := by
  intro x y hxy
  simp only [liftG]
  split_ifs
  · exact hX _ _ hxy
  · rfl

lemma SPf_liftCtrl (X : Matrix ((Fin K × G.C) × SaltPub G K) ((Fin K × G.C) × SaltPub G K) ℂ)
    (hX : SPc G K X) (b : A × alg.W → Bool) :
    SPf G K hK alg w (liftCtrl (saltedWith G K hK w) alg X b) := by
  intro x y hxy
  simp only [liftCtrl]
  split_ifs with h1 h2 h3
  · exact hX _ _ hxy
  · exact absurd (by rw [h3]) hxy
  · rfl
  · rfl

lemma SPf_liftA (Y : Matrix (SaltPub G K × A × alg.W) (SaltPub G K × A × alg.W) ℂ) :
    SPf G K hK alg w (liftA (saltedWith G K hK w) alg Y) := by
  intro x y hxy
  simp only [liftA]
  rw [if_neg]; intro h; exact hxy (by rw [h])

lemma SPf_advRunTo (H : (saltSpace Ω K hK).F) (k : ℕ) :
    SPf G K hK alg w (advRunTo (saltedWith G K hK w) alg H k) := by
  induction k with
  | zero => exact SPf_liftA w _
  | succ k ih =>
    refine ((SPf_liftA w _).mul w (SPf_liftCtrl w _ ?_ _)).mul w ih
    exact SPc.runTo _ (SPc_saltIface) H 1

lemma SPf_jointU (H : (saltSpace Ω K hK).F) :
    SPf G K hK alg w (jointU (saltedWith G K hK w) alg H) := by
  refine ((SPf_liftG w _ ?_).mul w (SPf_advRunTo w H _)).mul w (SPf_liftG w _ ?_)
  · exact SPc.runTo _ (SPc_saltLift _) H _
  · exact SPc.runTo _ (SPc_saltLift _) H _

lemma SPf_conjTranspose {X : Matrix (Full (saltedWith G K hK w) alg)
    (Full (saltedWith G K hK w) alg) ℂ} (hX : SPf G K hK alg w X) : SPf G K hK alg w Xᴴ := by
  intro x y hxy
  rw [conjTranspose_apply, hX y x (Ne.symm hxy), star_zero]

lemma SPf_diag (d : Full (saltedWith G K hK w) alg → ℂ) : SPf G K hK alg w (diagonal d) := by
  intro x y hxy
  rw [diagonal_apply_ne]
  intro h; exact hxy (by rw [h])

lemma SPf_sandwich (H : (saltSpace Ω K hK).F) (d : Full (saltedWith G K hK w) alg → ℂ) :
    SPf G K hK alg w ((jointU (saltedWith G K hK w) alg H)ᴴ * diagonal d *
      jointU (saltedWith G K hK w) alg H) :=
  ((SPf_conjTranspose w (SPf_jointU w H)).mul w (SPf_diag w d)).mul w (SPf_jointU w H)

end SaltId

section SaltId2
variable {Ω : OracleSpace} (G : Game Ω) (K : ℕ) (hK : 0 < K) {T : ℕ} {A : Type} [Fintype A]
  [DecidableEq A] (alg : OnlineAlg (SaltPub G K) T A)

lemma advRunTo_eq (w1 w2 : Fin K → ℂ) (H : (saltSpace Ω K hK).F) (k : ℕ) :
    advRunTo (saltedWith G K hK w1) alg H k = advRunTo (saltedWith G K hK w2) alg H k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [advRunTo]; rw [ih]; rfl

lemma Yentry_eq (w : Fin K → ℂ) (H : (saltSpace Ω K hK).F)
    (d : Full (saltedWith G K hK (fun _ => 1)) alg → ℂ) (x y : Full (saltedWith G K hK (fun _ => 1)) alg) :
    ((jointU (saltedWith G K hK w) alg H)ᴴ *
      diagonal (n := Full (saltedWith G K hK w) alg) d *
      jointU (saltedWith G K hK w) alg H) x y =
    ((jointU (saltedWith G K hK (fun _ => 1)) alg H)ᴴ * diagonal d *
      jointU (saltedWith G K hK (fun _ => 1)) alg H) x y := by
  unfold jointU; rw [advRunTo_eq G K hK alg w (fun _ => 1)]; rfl

omit [Fintype A] [DecidableEq A] in
lemma restInit_w (w : Fin K → ℂ) (r : alg.W × ((Fin K × G.C) × SaltPub G K)) :
    restInit (saltedWith G K hK w) alg r =
      w r.2.1.1 * restInit (saltedWith G K hK (fun _ => 1)) alg r := by
  simp only [restInit, saltedWith]
  split_ifs <;> ring

lemma pulled_w (w : Fin K → ℂ) (H : (saltSpace Ω K hK).F)
    (d : Full (saltedWith G K hK (fun _ => 1)) alg → ℂ) (a a' : A) :
    pulledOp (saltedWith G K hK w) alg H (diagonal d) a a' =
      ∑ r : alg.W × ((Fin K × G.C) × SaltPub G K), ∑ r' : alg.W × ((Fin K × G.C) × SaltPub G K),
        (star (w r.2.1.1) * w r'.2.1.1) *
        (star (restInit (saltedWith G K hK (fun _ => 1)) alg r) *
          ((jointU (saltedWith G K hK (fun _ => 1)) alg H)ᴴ * diagonal d *
            jointU (saltedWith G K hK (fun _ => 1)) alg H) (a, r) (a', r') *
          restInit (saltedWith G K hK (fun _ => 1)) alg r') := by
  unfold pulledOp
  apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro r' _
  rw [restInit_w G K hK alg w r, restInit_w G K hK alg w r', star_mul']
  have key : ∀ z1 z2 : ℂ, z1 = z2 →
      star (w r.2.1.1) * star (restInit (saltedWith G K hK (fun _ => 1)) alg r) * z1 *
        (w r'.2.1.1 * restInit (saltedWith G K hK (fun _ => 1)) alg r') =
      star (w r.2.1.1) * w r'.2.1.1 * (star (restInit (saltedWith G K hK (fun _ => 1)) alg r) *
        z2 * restInit (saltedWith G K hK (fun _ => 1)) alg r') := by
    intro z1 z2 h; rw [h]; ring
  exact key _ _ (Yentry_eq G K hK alg w H d (a, r) (a', r'))

lemma pulledOp_unif (H : (saltSpace Ω K hK).F)
    (d : Full (saltedWith G K hK (fun _ => 1)) alg → ℂ) (a a' : A) :
    pulledOp (saltedGame G K hK) alg H (diagonal d) a a' =
      (1 / (K : ℂ)) * ∑ s, pulledOp (saltedFixed G K hK s) alg H (diagonal d) a a' := by
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hY := SPf_sandwich (G := G) (K := K) (hK := hK) (alg := alg) (fun _ => 1) H d
  refine (pulled_w G K hK alg _ H d a a').trans ?_
  have hR : ∀ s, pulledOp (saltedFixed G K hK s) alg H (diagonal d) a a' =
      ∑ r : alg.W × ((Fin K × G.C) × SaltPub G K), ∑ r' : alg.W × ((Fin K × G.C) × SaltPub G K),
        (star ((fun s' => if s' = s then (1 : ℂ) else 0) r.2.1.1) *
          (fun s' => if s' = s then (1 : ℂ) else 0) r'.2.1.1) *
        (star (restInit (saltedWith G K hK (fun _ => 1)) alg r) *
          ((jointU (saltedWith G K hK (fun _ => 1)) alg H)ᴴ * diagonal d *
            jointU (saltedWith G K hK (fun _ => 1)) alg H) (a, r) (a', r') *
          restInit (saltedWith G K hK (fun _ => 1)) alg r') := fun s =>
    pulled_w G K hK alg _ H d a a'
  rw [Finset.sum_congr rfl (fun s _ => hR s)]
  set Z : alg.W × ((Fin K × G.C) × SaltPub G K) → alg.W × ((Fin K × G.C) × SaltPub G K) → ℂ :=
    fun r r' => star (restInit (saltedWith G K hK (fun _ => 1)) alg r) *
      ((jointU (saltedWith G K hK (fun _ => 1)) alg H)ᴴ * diagonal d *
        jointU (saltedWith G K hK (fun _ => 1)) alg H) (a, r) (a', r') *
      restInit (saltedWith G K hK (fun _ => 1)) alg r' with hZ
  have hswap : (1 / (K : ℂ)) * ∑ s : Fin K, ∑ r : alg.W × ((Fin K × G.C) × SaltPub G K),
      ∑ r' : alg.W × ((Fin K × G.C) × SaltPub G K),
        (star ((fun s' => if s' = s then (1 : ℂ) else 0) r.2.1.1) *
          (fun s' => if s' = s then (1 : ℂ) else 0) r'.2.1.1) * Z r r' =
      ∑ r : alg.W × ((Fin K × G.C) × SaltPub G K), ∑ r' : alg.W × ((Fin K × G.C) × SaltPub G K),
        (1 / (K : ℂ)) * ((if r.2.1.1 = r'.2.1.1 then (1 : ℂ) else 0) * Z r r') := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r' _
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 2
    rw [Finset.sum_eq_single r.2.1.1]
    · simp [eq_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rw [hswap]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro r' _
  have hc : star (((Real.sqrt K)⁻¹ : ℂ)) * ((Real.sqrt K)⁻¹ : ℂ) = 1 / (K : ℂ) := by
    rw [show star (((Real.sqrt K)⁻¹ : ℂ)) = ((Real.sqrt K)⁻¹ : ℂ) by simp [Complex.conj_ofReal]]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg K)]
    push_cast; ring
  simp only [hc]
  by_cases hs : r.2.1.1 = r'.2.1.1
  · rw [if_pos hs, one_mul]
  · have h0 : ((jointU (saltedWith G K hK (fun _ => 1)) alg H)ᴴ * diagonal d *
        jointU (saltedWith G K hK (fun _ => 1)) alg H) (a, r) (a', r') = 0 := hY (a, r) (a', r') hs
    rw [if_neg hs, zero_mul, mul_zero]
    simp only [hZ, h0, mul_zero, zero_mul]

lemma gameOp_unif (H : (saltSpace Ω K hK).F) (a a' : A) :
    gameOp (saltedGame G K hK) alg H a a' =
      (1 / (K : ℂ)) * ∑ s, gameOp (saltedFixed G K hK s) alg H a a' := by
  have hacc : pulledOp (saltedGame G K hK) alg H (accProj (saltedGame G K hK) alg) a a' =
      (1 / (K : ℂ)) * ∑ s, pulledOp (saltedFixed G K hK s) alg H
        (accProj (saltedFixed G K hK s) alg) a a' :=
    pulledOp_unif G K hK alg H
      (fun r => if (saltedWith G K hK (fun _ => 1)).win r.2.2 then 1 else 0) a a'
  have hrej : pulledOp (saltedGame G K hK) alg H (rejProj (saltedGame G K hK) alg) a a' =
      (1 / (K : ℂ)) * ∑ s, pulledOp (saltedFixed G K hK s) alg H
        (rejProj (saltedFixed G K hK s) alg) a a' :=
    pulledOp_unif G K hK alg H
      (fun r => if (saltedWith G K hK (fun _ => 1)).win r.2.2 then 0 else 1) a a'
  have hk1 : (saltedGame G K hK).kind = G.kind := rfl
  have hk2 : ∀ s, (saltedFixed G K hK s).kind = G.kind := fun _ => rfl
  rcases hk : G.kind with _ | _
  · simp only [gameOp, hk1, hk2, hk]
    exact hacc
  · simp only [gameOp, hk1, hk2, hk, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [hacc, hrej, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _; ring

lemma purOp_unif : purOp (saltedGame G K hK) alg = avgSaltOp G K hK alg := by
  ext r c
  unfold avgSaltOp
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [purOp]
  split_ifs with h
  · exact gameOp_unif G K hK alg r.1 r.2 c.2
  · simp

end SaltId2
end CY

namespace CY

def blkM {S C Q P : Type} [DecidableEq S] [DecidableEq Q]
    (B : S × Q → Matrix (C × P) (C × P) ℂ) : Matrix ((S × C) × (Q × P)) ((S × C) × (Q × P)) ℂ :=
  fun r c => if r.1.1 = c.1.1 ∧ r.2.1 = c.2.1 then B (r.1.1, r.2.1) (r.1.2, r.2.2) (c.1.2, c.2.2)
    else 0

lemma blk_unitary {S C Q P : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]
    (B : S × Q → Matrix (C × P) (C × P) ℂ) (hB : ∀ l, B l ∈ unitaryGroup (C × P) ℂ) :
    blkM B ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff']
  ext ⟨⟨s, cb⟩, ⟨q, pb⟩⟩ ⟨⟨s', cb'⟩, ⟨q', pb'⟩⟩
  simp only [mul_apply, star_apply, one_apply, blkM]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_comm, Finset.sum_eq_single q]
    · by_cases h : s = s' ∧ q = q'
      · obtain ⟨rfl, rfl⟩ := h
        have hu := congrFun (congrFun (mem_unitaryGroup_iff'.mp (hB (s, q))) (cb, pb)) (cb', pb')
        simp only [mul_apply, star_apply, one_apply, Fintype.sum_prod_type] at hu
        simp only [and_self, if_true, Prod.mk.injEq, true_and]
        convert hu using 2
        · simp [Prod.ext_iff]
      · simp only [Prod.mk.injEq]
        rw [if_neg (by tauto)]
        apply Finset.sum_eq_zero; intro cb'' _; apply Finset.sum_eq_zero; intro pb'' _
        by_cases h1 : s = s'
        · have h2 : q ≠ q' := fun h2 => h ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
    · intro b _ hb
      apply Finset.sum_eq_zero; intro cb'' _; apply Finset.sum_eq_zero; intro pb'' _
      simp [Ne.symm hb, hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro cb'' _; apply Finset.sum_eq_zero; intro q'' _
    apply Finset.sum_eq_zero; intro pb'' _
    simp [Ne.symm hb, hb]
  · simp

variable {Ω : OracleSpace} (G : Game Ω) (K : ℕ) (hK : 0 < K)

lemma saltLift_WF {t : ℕ} (c : QCirc Ω (G.C × G.Pub) t) (hc : c.WF) :
    (saltLiftCirc G K hK c).WF := by
  intro i hi
  exact blk_unitary (fun _ => c.U i) (fun _ => hc i hi)

lemma saltIface_WF (hc : G.iface.WF) : (saltIface G K hK).WF := by
  intro i hi
  have := blk_unitary (S := Fin K) (C := G.C) (Q := Fin K × Fin K × (Ω.X × Fin Ω.m)) (P := G.Pub)
    (fun l => if l.2.2.1 = l.1 then G.iface.U i else 1)
    (fun l => by
      by_cases h : l.2.2.1 = l.1
      · simp only [h, if_true]; exact hc i hi
      · simp only [h, if_false]; exact Submonoid.one_mem _)
  have heq : (saltIface G K hK).U i =
      blkM (S := Fin K) (C := G.C) (Q := Fin K × Fin K × (Ω.X × Fin Ω.m)) (P := G.Pub)
        (fun l => if l.2.2.1 = l.1 then G.iface.U i else 1) := by
    ext r c
    simp only [saltIface, blkM]
    by_cases h1 : r.1.1 = c.1.1 ∧ r.2.1 = c.2.1
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : r.2.1.2.1 = r.1.1
      · simp [h2]
      · simp only [h2, if_false, one_apply, Prod.mk.injEq]
    · rw [if_neg h1, if_neg h1]
  show (saltIface G K hK).U i ∈ unitaryGroup _ ℂ
  rw [heq]; exact this

lemma saltedGame_WF (hG : G.WF) : (saltedGame G K hK).WF := by
  obtain ⟨hinit, hs, hi, hv⟩ := hG
  refine ⟨?_, saltLift_WF G K hK _ hs, saltIface_WF G K hK hi, saltLift_WF G K hK _ hv⟩
  unfold IsUnitVec at hinit ⊢
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hw : Complex.normSq (((Real.sqrt K)⁻¹ : ℂ)) = 1 / (K : ℝ) := by
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt hKpos.le, one_div]
  show ∑ x : (Fin K × G.C) × SaltPub G K, Complex.normSq (((Real.sqrt K)⁻¹ : ℂ) *
    (if x.2.1.1 = x.1.1 ∧ x.2.1.2.1 = x.1.1 ∧ x.2.1.2.2 = Ω.q0 then 1 else 0) *
    G.init (x.1.2, x.2.2)) = 1
  have key : ∀ x : (Fin K × G.C) × SaltPub G K,
      Complex.normSq (((Real.sqrt K)⁻¹ : ℂ) *
        (if x.2.1.1 = x.1.1 ∧ x.2.1.2.1 = x.1.1 ∧ x.2.1.2.2 = Ω.q0 then 1 else 0) *
        G.init (x.1.2, x.2.2)) =
      1 / (K : ℝ) * ((if x.2.1 = (x.1.1, x.1.1, Ω.q0) then 1 else 0) *
        Complex.normSq (G.init (x.1.2, x.2.2))) := by
    intro x
    obtain ⟨⟨s0, cb⟩, ⟨⟨s1, s2, q⟩, pb⟩⟩ := x
    simp only [Prod.mk.injEq]
    split_ifs <;> simp [hw]
  rw [Finset.sum_congr rfl (fun x _ => key x), ← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  have inner : ∀ (sc : Fin K × G.C), ∑ y : SaltPub G K,
      (if y.1 = (sc.1, sc.1, Ω.q0) then (1 : ℝ) else 0) * Complex.normSq (G.init (sc.2, y.2)) =
      ∑ pb : G.Pub, Complex.normSq (G.init (sc.2, pb)) := by
    intro sc
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (sc.1, sc.1, Ω.q0)]
    · simp
    · intro b _ hb; apply Finset.sum_eq_zero; intro pb _; simp [hb]
    · simp
  simp only [inner]
  rw [Fintype.sum_prod_type]
  have h2 : ∑ cb : G.C, ∑ pb : G.Pub, Complex.normSq (G.init (cb, pb)) = 1 := by
    rw [← hinit, Fintype.sum_prod_type]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

end CY

namespace CY
open CX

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

lemma opNorm_tensorId_projLe_le {Ωs : OracleSpace} (hh : Hier Ωs) (P : ℕ) (A : Type) [Fintype A]
    [DecidableEq A] : opNorm (tensorId A (projMat (hh.L P))) ≤ 1 := by
  apply opNorm_le_of _ 1 zero_le_one
  intro v
  rw [one_pow, one_mul, normSq_prod, normSq_prod]
  apply Finset.sum_le_sum; intro a _
  have : (fun H => (tensorId A (projMat (hh.L P)) *ᵥ v) (H, a)) =
      projMat (hh.L P) *ᵥ (fun H => v (H, a)) := by
    funext H; rw [tensorId_mulVec_apply]
  rw [this]
  exact normSq_projMat_le _ _

lemma projMat_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) : (projMat K).IsHermitian := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.map_star' K.starProjection
  rw [(isSelfAdjoint_starProjection K).star_eq] at h
  unfold projMat Matrix.IsHermitian
  rw [← star_eq_conjTranspose]
  exact h.symm

lemma tensorId_projLe_isHermitian {Ωs : OracleSpace} (hh : Hier Ωs) (P : ℕ) (A : Type) [DecidableEq A] :
    (tensorId A (projMat (hh.L P))).IsHermitian := by
  unfold tensorId Matrix.IsHermitian
  rw [conjTranspose_kronecker, conjTranspose_one, (projMat_isHermitian (hh.L P)).eq]

lemma expect_sandwich {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ)
    (hX : X.IsHermitian) (v : ι → ℂ) (hv : X *ᵥ v = v) : expect (X * Y * X) v = expect Y v := by
  unfold expect
  rw [← mulVec_mulVec, ← mulVec_mulVec, hv, dotProduct_mulVec]
  congr 1
  rw [← hX.eq, ← star_mulVec, hv]

section Moments

variable {Ωs : OracleSpace} {hh : Hier Ωs} (G : Game Ωs) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
  (alg : OnlineAlg G.Pub T A)

lemma opNorm_purOp_le (hG : G.WF) (halg : alg.WF) : opNorm (purOp G alg) ≤ 1 := by
  have h33 := (theorem_3_3 Ωs G hG T A alg halg).1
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
    sizeNorm (projMat (hh.L P)) (purOp G alg) ≤ 1 := by
  unfold sizeNorm
  have h1 := opNorm_tensorId_projLe_le hh P A
  have h2 := opNorm_purOp_le G alg hG halg
  have h0 := opNorm_nonneg' (tensorId A (projMat (hh.L P)))
  have h0' := opNorm_nonneg' (purOp G alg)
  calc opNorm (tensorId A (projMat (hh.L P)) * purOp G alg * tensorId A (projMat (hh.L P)))
      ≤ opNorm (tensorId A (projMat (hh.L P)) * purOp G alg) * opNorm (tensorId A (projMat (hh.L P))) :=
        opNorm_mul_le _ _
    _ ≤ (opNorm (tensorId A (projMat (hh.L P))) * opNorm (purOp G alg)) *
          opNorm (tensorId A (projMat (hh.L P))) :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) h0
    _ ≤ (1 * 1) * 1 := by
        apply mul_le_mul (mul_le_mul h1 h2 h0' zero_le_one) h1 h0 (by norm_num)
    _ = 1 := by ring

end Moments

/-- `|Ω_F⟩ ⊗ |a⟩` -/
noncomputable def v0 (F A : Type) [Fintype F] [DecidableEq A] (a : A) : F × A → ℂ :=
  fun p => if p.2 = a then ((Real.sqrt (Fintype.card F : ℝ))⁻¹ : ℂ) else 0

lemma v0_InL {Ωs : OracleSpace} (hh : Hier Ωs)
    (hconst : ∀ c : ℂ, (toLp 2 (fun _ : Ωs.F => c) : EuclideanSpace ℂ Ωs.F) ∈ hh.L 0)
    {A : Type} [DecidableEq A] (a : A) :
    InH hh 0 (v0 Ωs.F A a) := by
  intro b
  by_cases h : b = a
  · simp only [v0, h, if_true]; exact hconst _
  · simp only [v0, h, if_false]; exact hconst 0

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

variable {Ωs : OracleSpace} {hh : Hier Ωs} (G : Game Ωs) {T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
  (alg : OnlineAlg G.Pub T A)

/-- `M_E^k (|Ω_F⟩ ⊗ |a⟩)` -/
noncomputable def vk (a : A) : ℕ → (Ωs.F × A → ℂ)
  | 0 => v0 Ωs.F A a
  | k + 1 => purOp G alg *ᵥ vk a k

lemma vk_apply (a : A) (k : ℕ) (p : Ωs.F × A) :
    vk G alg a k p =
      ((Real.sqrt (Fintype.card Ωs.F : ℝ))⁻¹ : ℂ) * ((gameOp G alg p.1) ^ k) p.2 a := by
  induction k generalizing p with
  | zero =>
    simp only [vk, v0, pow_zero, one_apply]
    split_ifs <;> simp
  | succ k ih =>
    show (purOp G alg *ᵥ vk G alg a k) p = _
    rw [purOp_mulVec]
    simp only [act, ih, pow_succ', Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _; ring

lemma vk_InL (hconst : ∀ c : ℂ, (toLp 2 (fun _ : Ωs.F => c) : EuclideanSpace ℂ Ωs.F) ∈ hh.L 0) (a : A) (k : ℕ) : InH hh (k * G.r T) (vk G alg a k) := by
  induction k with
  | zero =>
    show InH hh (0 * G.r T) (v0 Ωs.F A a)
    rw [zero_mul]; exact v0_InL hh hconst a
  | succ k ih =>
    have := purOp_InL G alg _ _ ih
    rwa [show k * G.r T + G.r T = (k + 1) * G.r T by ring] at this

lemma normSq_vk (hE : ∀ H, (gameOp G alg H).IsHermitian) (a : A) (k : ℕ) :
    normSq (vk G alg a k) =
      (1 / (Fintype.card Ωs.F : ℝ)) * ∑ H, (((gameOp G alg H) ^ (2 * k)) a a).re := by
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

end CY

namespace CY
open CX

lemma core_pos {Ωs : OracleSpace} (hh : Hier Ωs)
    (hconst : ∀ c : ℂ, (toLp 2 (fun _ : Ωs.F => c) : EuclideanSpace ℂ Ωs.F) ∈ hh.L 0)
    (G : Game Ωs) (hG : G.WF) (S T : ℕ) (hS : 1 ≤ S)
    (alg : OnlineAlg G.Pub T (Fin S → Bool)) (halg : alg.WF)
    (ρ : Ωs.F → Matrix (Fin S → Bool) (Fin S → Bool) ℂ) (hρ : ∀ H, IsDensity (ρ H)) :
    ‖(1 / (Fintype.card Ωs.F : ℂ)) * ∑ H, trace (ρ H * gameOp G alg H)‖ ≤
      Real.sqrt 2 * sizeNorm (projMat (hh.L (S * G.r T))) (purOp G alg) := by
  have hn : (0 : ℝ) < (Fintype.card Ωs.F : ℝ) := by exact_mod_cast Fintype.card_pos
  have h33 := theorem_3_3 Ωs G hG T (Fin S → Bool) alg halg
  have hE : ∀ H, (gameOp G alg H).IsHermitian := fun H => (h33.1 H).1
  set β := sizeNorm (projMat (hh.L (S * G.r T))) (purOp G alg) with hβdef
  have hβ : 0 ≤ β := opNorm_nonneg' _
  set PP := tensorId (Fin S → Bool) (projMat (hh.L (S * G.r T))) with hPi
  have hstep : ∀ j, j < S → ∀ a : Fin S → Bool,
      ‖(toLp 2 (vk G alg a (j+1)) : EuclideanSpace ℂ (Ωs.F × (Fin S → Bool)))‖ ≤
        β * ‖(toLp 2 (vk G alg a j) : EuclideanSpace ℂ (Ωs.F × (Fin S → Bool)))‖ := by
    intro j hj a
    have h1 : PP *ᵥ vk G alg a j = vk G alg a j :=
      (inH_iff hh _ _).mpr ((vk_InL G alg hconst a j).mono (Nat.mul_le_mul_right _ hj.le))
    have h2 : PP *ᵥ vk G alg a (j+1) = vk G alg a (j+1) :=
      (inH_iff hh _ _).mpr ((vk_InL G alg hconst a (j+1)).mono (Nat.mul_le_mul_right _ hj))
    have h3 : vk G alg a (j+1) = (PP * purOp G alg * PP) *ᵥ vk G alg a j := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h1]
      exact h2.symm
    rw [h3]
    exact norm_mulVec_le _ _
  have hpow : ∀ j, j ≤ S → ∀ a : Fin S → Bool,
      ‖(toLp 2 (vk G alg a j) : EuclideanSpace ℂ (Ωs.F × (Fin S → Bool)))‖ ≤ β ^ j := by
    intro j
    induction j with
    | zero =>
      intro _ a
      have h := normSq_v0 Ωs.F (Fin S → Bool) a
      rw [normSq_eq_norm_sq] at h
      have hnn := norm_nonneg (toLp 2 (v0 Ωs.F (Fin S → Bool) a) :
        EuclideanSpace ℂ (Ωs.F × (Fin S → Bool)))
      show ‖(toLp 2 (v0 Ωs.F (Fin S → Bool) a) :
        EuclideanSpace ℂ (Ωs.F × (Fin S → Bool)))‖ ≤ β ^ 0
      rw [pow_zero]; nlinarith
    | succ j ih =>
      intro hj a
      calc _ ≤ β * _ := hstep j (by omega) a
        _ ≤ β * β ^ j := mul_le_mul_of_nonneg_left (ih (by omega) a) hβ
        _ = β ^ (j+1) := by ring
  have hmom : ∀ a : Fin S → Bool, normSq (vk G alg a S) ≤ β ^ (2 * S) := by
    intro a
    rw [normSq_eq_norm_sq, pow_mul']
    exact pow_le_pow_left₀ (norm_nonneg _) (hpow S le_rfl a) 2
  have hsum : (1 / (Fintype.card Ωs.F : ℝ)) *
      ∑ H, (trace ((gameOp G alg H) ^ (2 * S))).re ≤
      (Fintype.card (Fin S → Bool) : ℝ) * β ^ (2 * S) := by
    have : (1 / (Fintype.card Ωs.F : ℝ)) * ∑ H, (trace ((gameOp G alg H) ^ (2 * S))).re =
        ∑ a, normSq (vk G alg a S) := by
      simp only [normSq_vk G alg hE]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl; intro H _
      simp [Matrix.trace, Complex.re_sum]
    rw [this]
    calc ∑ a, normSq (vk G alg a S) ≤ ∑ _a : Fin S → Bool, β ^ (2 * S) :=
          Finset.sum_le_sum fun a _ => hmom a
      _ = _ := by simp
  have hcardA : (Fintype.card (Fin S → Bool) : ℝ) = 2 ^ S := by simp
  set m := (1 / (Fintype.card Ωs.F : ℝ)) * ∑ H, ‖trace (ρ H * gameOp G alg H)‖
    with hm_def
  have hx : ‖(1 / (Fintype.card Ωs.F : ℂ)) * ∑ H, trace (ρ H * gameOp G alg H)‖ ≤ m := by
    rw [norm_mul, hm_def]
    have : ‖(1 / (Fintype.card Ωs.F : ℂ))‖ = 1 / (Fintype.card Ωs.F : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [this]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hm0 : 0 ≤ m := by positivity
  have hw : ∑ _H : Ωs.F, (1 / (Fintype.card Ωs.F : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have hm : m ^ (2 * S) ≤ (2 * β ^ 2) ^ S := by
    calc m ^ (2 * S) = (∑ H, (1 / (Fintype.card Ωs.F : ℝ)) *
          ‖trace (ρ H * gameOp G alg H)‖) ^ (2 * S) := by rw [hm_def, Finset.mul_sum]
      _ ≤ ∑ H, (1 / (Fintype.card Ωs.F : ℝ)) * ‖trace (ρ H * gameOp G alg H)‖ ^ (2 * S) :=
          Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun _ _ => by positivity) hw
            (fun _ _ => norm_nonneg _) _
      _ ≤ ∑ H, (1 / (Fintype.card Ωs.F : ℝ)) *
            (trace ((gameOp G alg H) ^ (2 * S))).re := by
          apply Finset.sum_le_sum; intro H _
          exact mul_le_mul_of_nonneg_left (trace_density_mul_pow_le _ _ (hρ H) (hE H) S)
            (by positivity)
      _ = (1 / (Fintype.card Ωs.F : ℝ)) *
            ∑ H, (trace ((gameOp G alg H) ^ (2 * S))).re := by rw [Finset.mul_sum]
      _ ≤ (Fintype.card (Fin S → Bool) : ℝ) * β ^ (2 * S) := hsum
      _ = (2 * β ^ 2) ^ S := by rw [hcardA, mul_pow, ← pow_mul]
  have hm2 : m ^ 2 ≤ 2 * β ^ 2 := by
    rw [pow_mul] at hm
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : S ≠ 0)).mp hm
  have hmle : m ≤ Real.sqrt 2 * β := by
    rw [← Real.sqrt_sq hm0, ← Real.sqrt_sq hβ, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hm2
  exact hx.trans hmle

lemma core_zero {Ωs : OracleSpace} (hh : Hier Ωs)
    (hconst : ∀ c : ℂ, (toLp 2 (fun _ : Ωs.F => c) : EuclideanSpace ℂ Ωs.F) ∈ hh.L 0)
    (G : Game Ωs) (hG : G.WF) (T : ℕ)
    (alg : OnlineAlg G.Pub T (Fin 0 → Bool)) (halg : alg.WF)
    (ρ : Ωs.F → Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) (hρ : ∀ H, IsDensity (ρ H)) :
    ‖(1 / (Fintype.card Ωs.F : ℂ)) * ∑ H, trace (ρ H * gameOp G alg H)‖ ≤
      Real.sqrt 2 * sizeNorm (projMat (hh.L 0)) (purOp G alg) := by
  set a0 : Fin 0 → Bool := fun i => i.elim0
  have huniq : ∀ b : Fin 0 → Bool, b = a0 := fun b => funext fun i => i.elim0
  set c : ℂ := ((Real.sqrt (Fintype.card Ωs.F : ℝ))⁻¹ : ℂ) with hc
  set PP := tensorId (Fin 0 → Bool) (projMat (hh.L 0))
  have hv : PP *ᵥ v0 Ωs.F (Fin 0 → Bool) a0 = v0 Ωs.F (Fin 0 → Bool) a0 :=
    (inH_iff hh _ _).mpr (v0_InL hh hconst a0)
  have hsum1 : ∀ f : (Fin 0 → Bool) → ℂ, ∑ b, f b = f a0 := by
    intro f
    rw [Fintype.sum_unique]; congr 1
  have htr : ∀ H, trace (ρ H * gameOp G alg H) = gameOp G alg H a0 a0 := by
    intro H
    have h1 : ρ H a0 a0 = 1 := by
      have := (hρ H).2
      rw [Matrix.trace, hsum1] at this
      exact this
    rw [Matrix.trace, hsum1, diag_apply, Matrix.mul_apply, hsum1, h1, one_mul]
  have hcc : star c * c = (1 / (Fintype.card Ωs.F : ℂ)) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hc, normSq_unifc]
    push_cast; ring
  have hexp : expect (purOp G alg) (v0 Ωs.F (Fin 0 → Bool) a0) =
      (1 / (Fintype.card Ωs.F : ℂ)) * ∑ H, trace (ρ H * gameOp G alg H) := by
    have hM : purOp G alg *ᵥ v0 Ωs.F (Fin 0 → Bool) a0 = vk G alg a0 1 := rfl
    unfold expect
    rw [hM, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro H _
    rw [hsum1, Pi.star_apply, vk_apply, htr H, pow_one]
    simp only [v0, if_true]
    rw [← mul_assoc, hcc]
  have hβ0 : 0 ≤ sizeNorm (projMat (hh.L 0)) (purOp G alg) := opNorm_nonneg' _
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    rwa [Real.sqrt_one] at this
  rw [← hexp, ← expect_sandwich PP (purOp G alg) (tensorId_projLe_isHermitian hh 0 _) _ hv]
  calc ‖expect (PP * purOp G alg * PP) (v0 Ωs.F (Fin 0 → Bool) a0)‖
      ≤ opNorm (PP * purOp G alg * PP) * normSq (v0 Ωs.F (Fin 0 → Bool) a0) :=
        expect_norm_le _ _
    _ = sizeNorm (projMat (hh.L 0)) (purOp G alg) := by rw [normSq_v0, mul_one]; rfl
    _ ≤ Real.sqrt 2 * sizeNorm (projMat (hh.L 0)) (purOp G alg) := by nlinarith

end CY

namespace CY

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


lemma salted_const (Ω : BaseModel) (K : ℕ) (hK : 0 < K) (c : ℂ) :
    (toLp 2 (fun _ : Fin K → Ω.space.F => c) : EuclideanSpace ℂ (Fin K → Ω.space.F)) ∈
      saltedL Ω K 0 := by
  have hgen : prodVec (fun _ : Fin K => (toLp 2 (fun _ : Ω.space.F => (1 : ℂ)) :
      EuclideanSpace ℂ Ω.space.F)) ∈ saltedL Ω K 0 := by
    apply Submodule.subset_span
    refine ⟨fun _ => 0, _, by simp, fun t => ?_, rfl⟩
    unfold BaseModel.Dexact; simp only [if_true]; exact const_mem_L0 Ω 1
  have : (toLp 2 (fun _ : Fin K → Ω.space.F => c) : EuclideanSpace ℂ (Fin K → Ω.space.F)) =
      c • prodVec (fun _ : Fin K => (toLp 2 (fun _ : Ω.space.F => (1 : ℂ)) :
        EuclideanSpace ℂ Ω.space.F)) := by
    ext H; simp [prodVec]
  rw [this]; exact Submodule.smul_mem _ _ hgen

lemma saltedOpSup_bdd (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (K : ℕ) (hK : 0 < K)
    (P T : ℕ) :
    BddAbove {x | ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
      (alg : OnlineAlg (SaltPub G K) T A),
      alg.WF ∧ x = sizeNorm (saltedProjLe Ω K P) (avgSaltOp G K hK alg)} := by
  refine ⟨1, ?_⟩
  rintro x ⟨A, _, _, alg, halg, rfl⟩
  rw [← purOp_unif G K hK alg]
  exact sizeNorm_le_one (hh := saltHier Ω K hK) (saltedGame G K hK) alg
    (saltedGame_WF G K hK hG) halg P

lemma saltedOpSup_nonneg (Ω : BaseModel) (G : Game Ω.space) (K : ℕ) (hK : 0 < K) (P T : ℕ) :
    0 ≤ saltedOpSup Ω G K hK P T := by
  apply Real.sSup_nonneg
  rintro x ⟨A, _, _, alg, halg, rfl⟩
  exact CX.opNorm_nonneg' _

end CY

/-- Corollary 3.6 for the salted database hierarchy (arXiv:2609.37467v1, p. 20). -/
theorem solution (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (K : ℕ)
    (hK : 0 < K) (S T : ℕ) :
    advQAI (saltedGame G K hK) S T ≤
      Real.sqrt 2 * saltedOpSup Ω G K hK (2 * S * (G.TS + T + G.TV)) T := by
  have hGs := CY.saltedGame_WF G K hK hG
  have hconst := CY.salted_const Ω K hK
  have hP : 2 * S * (G.TS + T + G.TV) = S * (saltedGame G K hK).r T := by
    show 2 * S * (G.TS + T + G.TV) = S * (2 * (G.TS + T + G.TV)); ring
  apply Real.sSup_le
  · rintro x ⟨alg, halg, ρ, hρ, rfl⟩
    rw [(theorem_3_3 _ (saltedGame G K hK) hGs T _ alg halg).2.2.1 ρ hρ]
    have hle : ∀ P : ℕ, sizeNorm (projMat (saltedL Ω K P)) (purOp (saltedGame G K hK) alg) ≤
        saltedOpSup Ω G K hK P T := by
      intro P
      have := le_csSup (CY.saltedOpSup_bdd Ω G hG K hK P T) ⟨_, inferInstance, inferInstance, alg,
        halg, rfl⟩
      rw [← CY.purOp_unif G K hK alg] at this
      exact this
    rcases Nat.eq_zero_or_pos S with hS | hS
    · subst hS
      have h1 := CY.core_zero (CY.saltHier Ω K hK) hconst (saltedGame G K hK) hGs T alg halg ρ hρ
      simp only [mul_zero, zero_mul]
      exact h1.trans (mul_le_mul_of_nonneg_left (hle 0) (Real.sqrt_nonneg _))
    · have h1 := CY.core_pos (CY.saltHier Ω K hK) hconst (saltedGame G K hK) hGs S T hS alg halg ρ hρ
      rw [hP]
      exact h1.trans (mul_le_mul_of_nonneg_left (hle _) (Real.sqrt_nonneg _))
  · exact mul_nonneg (Real.sqrt_nonneg _) (CY.saltedOpSup_nonneg Ω G K hK _ T)
