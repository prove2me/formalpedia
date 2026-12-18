-- Prove2me | solution 1 for ChainMapHierarchy.theorem_III_28
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:12:05.158348+00:00
-- url     : https://prove2.me/submissions/bf365572-f03e-4eec-a373-4f279ec2f68d

import Mathlib
import Definitions.hex_2e.hex_9e.Def_ChainMapHierarchy_IntraBlock
import Definitions.hex_86.hex_b8.Def_ChainMapHierarchy_ChainGates

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open BasedComplex

namespace CMH28

/-- The permutation matrix of a map `f` on configurations: `|y⟩ ↦ |f y⟩`. -/
def permOp {Q : Type} [Fintype Q] (f : Cfg Q → Cfg Q) : Op Q :=
  Matrix.of fun y' y => if y' = f y then 1 else 0

lemma permOp_mul {Q : Type} [Fintype Q] (f g : Cfg Q → Cfg Q) :
    permOp f * permOp g = permOp (f ∘ g) := by
  ext y' y
  simp only [permOp, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (g y)]
  · simp
  · intro m _ hm
    simp [hm]
  · simp

lemma permOp_conjTranspose {Q : Type} [Fintype Q] (f : Cfg Q → Cfg Q)
    (hf : ∀ y, f (f y) = y) : (permOp f)ᴴ = permOp f := by
  ext y' y
  simp only [permOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : y' = f y
  · have h2 : y = f y' := by rw [h, hf]
    rw [if_pos h, if_pos h2, star_one]
  · have h2 : ¬ y = f y' := by
      intro h2
      apply h
      rw [h2, hf]
    rw [if_neg h, if_neg h2, star_zero]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma cfg_add_self {Q : Type} (a : Q → ZMod 2) : a + a = 0 := by
  funext q
  simp [zmod2_add_self]

lemma xOp_eq {Q : Type} [Fintype Q] (a : Q → ZMod 2) :
    xOp a = permOp (fun t => t + a) := by
  ext s t
  simp [xOp, permOp]

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma sgn2_add (s t : ZMod 2) : sgn2 (s + t) = sgn2 s * sgn2 t := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp [sgn2, h11, h10]

lemma star_sgn2 (t : ZMod 2) : star (sgn2 t) = sgn2 t := by
  unfold sgn2
  split_ifs <;> simp

lemma dot_add_right {Q : Type} [Fintype Q] (b s t : Q → ZMod 2) :
    dot b (s + t) = dot b s + dot b t := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_add_left {Q : Type} [Fintype Q] (b c s : Q → ZMod 2) :
    dot (b + c) s = dot b s + dot c s := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma zOp_conjTranspose {Q : Type} [Fintype Q] (b : Q → ZMod 2) : (zOp b)ᴴ = zOp b := by
  simp [zOp, Matrix.diagonal_conjTranspose, Pi.star_def, star_sgn2]

lemma diag_perm_diag_perm {Q : Type} [Fintype Q] (g : Cfg Q → ℂ) (L : Cfg Q → Cfg Q)
    (hL : ∀ y, L (L y) = y) :
    Matrix.diagonal g * permOp L * Matrix.diagonal g * permOp L =
      Matrix.diagonal (fun y => g y * g (L y)) := by
  ext y' y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, permOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (L y)]
  · rw [hL]
    by_cases h : y' = y
    · subst h
      simp [Matrix.diagonal_apply_eq]
    · simp [h, Matrix.diagonal_apply_ne _ h]
  · intro m _ hm
    simp [hm]
  · simp

variable (C : F2Complex)

/-- The qubit part `φ_0` of `φ` acting on qubit configurations. -/
def Mq (φ : (ihom C.dual C.dual).ι → ZMod 2) (y : C.Qubit → ZMod 2) : C.Qubit → ZMod 2 :=
  fun e' => ∑ e : C.Qubit, φ (e.1, e'.1) * y e

lemma Mq_add (φ : (ihom C.dual C.dual).ι → ZMod 2) (y z : C.Qubit → ZMod 2) :
    Mq C φ (y + z) = Mq C φ y + Mq C φ z := by
  funext e'
  simp [Mq, mul_add, Finset.sum_add_distrib]

lemma Mq_sq (φ : (ihom C.dual C.dual).ι → ZMod 2) (hoff : BlockOffDiagonal C φ)
    (y : C.Qubit → ZMod 2) : Mq C φ (Mq C φ y) = 0 := by
  obtain ⟨Ctrl, Targ, hdisj, hCT⟩ := hoff
  funext e''
  simp only [Mq, Pi.zero_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero (fun e' _ => Finset.sum_eq_zero (fun e _ => ?_))
  by_cases h1 : φ (e'.1, e''.1) = 0
  · simp [h1]
  by_cases h2 : φ (e.1, e'.1) = 0
  · simp [h2]
  exfalso
  have hc := (hCT e' e'' h1).1
  have ht := (hCT e e' h2).2
  exact Set.disjoint_left.mp hdisj hc ht

/-- `L y = y + φ_0(y)`, the action of `V^φ_CNOT` on configurations. -/
def Lq (φ : (ihom C.dual C.dual).ι → ZMod 2) (y : C.Qubit → ZMod 2) : C.Qubit → ZMod 2 :=
  y + Mq C φ y

lemma Lq_Lq (φ : (ihom C.dual C.dual).ι → ZMod 2) (hoff : BlockOffDiagonal C φ)
    (y : C.Qubit → ZMod 2) : Lq C φ (Lq C φ y) = y := by
  simp only [Lq, Mq_add, Mq_sq C φ hoff, add_zero]
  rw [add_assoc, cfg_add_self, add_zero]

lemma vCNOT_eq (φ : (ihom C.dual C.dual).ι → ZMod 2) : vCNOT C φ = permOp (Lq C φ) := by
  ext y' y
  simp only [vCNOT, permOp, Lq, Matrix.of_apply]
  rfl

lemma part1 (φ : (ihom C.dual C.dual).ι → ZMod 2) (hoff : BlockOffDiagonal C φ)
    (a : C.Qubit → ZMod 2) :
    grpComm (vCNOT C φ) (xOp a) = xOp (fun e' => ∑ e : C.Qubit, φ (e.1, e'.1) * a e) := by
  have hinv : ∀ y, (fun t => t + a) ((fun t => t + a) y) = y := by
    intro y
    simp only
    rw [add_assoc, cfg_add_self, add_zero]
  rw [grpComm, vCNOT_eq, xOp_eq, xOp_eq, permOp_conjTranspose _ hinv,
    permOp_conjTranspose _ (Lq_Lq C φ hoff), permOp_mul, permOp_mul, permOp_mul]
  congr 1
  funext y
  simp only [Function.comp_apply, Lq, Mq_add, Mq_sq C φ hoff, add_zero]
  have h := cfg_add_self (Mq C φ y)
  have h2 := cfg_add_self a
  change y + Mq C φ y + a + (Mq C φ y + Mq C φ a) + a = y + Mq C φ a
  calc y + Mq C φ y + a + (Mq C φ y + Mq C φ a) + a
      = y + (Mq C φ y + Mq C φ y) + (a + a) + Mq C φ a := by abel
    _ = y + Mq C φ a := by rw [h, h2]; abel

lemma part2 (φ : (ihom C.dual C.dual).ι → ZMod 2) (hoff : BlockOffDiagonal C φ)
    (b : C.Qubit → ZMod 2) :
    grpComm (vCNOT C φ) (zOp b) = zOp (fun e => ∑ e' : C.Qubit, φ (e.1, e'.1) * b e') := by
  rw [grpComm, vCNOT_eq, zOp_conjTranspose, permOp_conjTranspose _ (Lq_Lq C φ hoff), zOp,
    diag_perm_diag_perm _ _ (Lq_Lq C φ hoff), zOp]
  congr 1
  funext y
  rw [← sgn2_add, Lq, dot_add_right, ← add_assoc, zmod2_add_self, zero_add]
  congr 1
  simp only [dot, Mq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun e' _ => ?_)
  ring


/-! ### Facts about the `0`-cycle `φ` -/

lemma deg_eq_of_ne (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (x y : C.ι) (h : φ (x, y) ≠ 0) : C.deg x = C.deg y := by
  by_contra hne
  apply h
  apply hφ.1 (x, y)
  show -C.deg y - -C.deg x ≠ 0
  omega

lemma ihom_bd_apply (x y : C.ι) (p : C.ι × C.ι) :
    (ihom C.dual C.dual).bd ((x, y) : C.ι × C.ι) p =
      (if x = p.1 then C.bd p.2 y else 0) + (if y = p.2 then C.bd x p.1 else 0) := by
  obtain ⟨p1, p2⟩ := p
  simp only [ihom, homBd, elemMap, dual, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  · by_cases hx : x = p1
    · rw [if_pos hx, Finset.sum_eq_single p2]
      · simp [hx]
      · intro m _ hm
        simp [hm]
      · simp
    · rw [if_neg hx]
      exact Finset.sum_eq_zero (fun m _ => by simp [hx])
  · by_cases hy : y = p2
    · rw [if_pos hy, Finset.sum_eq_single p1]
      · simp [hy]
      · intro m _ hm
        simp [hm]
      · simp
    · rw [if_neg hy]
      exact Finset.sum_eq_zero (fun m _ => by simp [hy])

/-- The chain-map identity `d φ = φ d` in coordinates. -/
lemma cm_identity (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (x y : C.ι) : ∑ m, C.bd m y * φ (x, m) = ∑ m, C.bd x m * φ (m, y) := by
  have h := congrFun (hφ.2 : (ihom C.dual C.dual).bdMap φ = 0) (x, y)
  simp only [bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h
  change ∑ p : C.ι × C.ι, (ihom C.dual C.dual).bd ((x, y) : C.ι × C.ι) p * φ p = 0 at h
  simp only [ihom_bd_apply, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type] at h
  have e1 : ∑ p1 : C.ι, ∑ p2 : C.ι, (if x = p1 then C.bd p2 y else 0) * φ (p1, p2) =
      ∑ m, C.bd m y * φ (x, m) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero (fun m _ => by simp [Ne.symm hb])
    · simp
  have e2 : ∑ p1 : C.ι, ∑ p2 : C.ι, (if y = p2 then C.bd x p1 else 0) * φ (p1, p2) =
      ∑ m, C.bd x m * φ (m, y) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have h' : (∑ m, C.bd m y * φ (x, m)) + (∑ m, C.bd x m * φ (m, y)) = 0 := by
    rw [← e1, ← e2]
    exact h
  have h2 := congrArg (· + ∑ m, C.bd x m * φ (m, y)) h'
  simp only [zero_add] at h2
  rw [add_assoc, zmod2_add_self, add_zero] at h2
  exact h2


lemma sum_qubit {β : Type} [AddCommMonoid β] (f : C.ι → β) :
    ∑ e : C.Qubit, f e.1 = ∑ x, if C.deg x = 0 then f x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun x => C.deg x = 0) (by simp) f).symm

/-- `φ_0ᵀ` acting on qubit configurations. -/
def MqT (φ : (ihom C.dual C.dual).ι → ZMod 2) (b : C.Qubit → ZMod 2) : C.Qubit → ZMod 2 :=
  fun e => ∑ e' : C.Qubit, φ (e.1, e'.1) * b e'

lemma dot_Mq (φ : (ihom C.dual C.dual).ι → ZMod 2) (z y : C.Qubit → ZMod 2) :
    dot z (Mq C φ y) = dot (MqT C φ z) y := by
  simp only [dot, Mq, MqT, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun e' _ => ?_))
  ring

lemma dot_zero_right {Q : Type} [Fintype Q] (z : Q → ZMod 2) : dot z 0 = 0 := by
  simp [dot]

lemma toQ_bdMap_mem_span (w : C.ι → ZMod 2) (hw : w ∈ C.degSubmodule 1) :
    C.toQ (C.bdMap w) ∈ Submodule.span (ZMod 2) C.zChecks := by
  have heq : C.toQ (C.bdMap w) = ∑ x, w x • C.toQ (C.bdMap (C.basisVec x)) := by
    funext e
    simp only [toQ, bdMap, basisVec, Matrix.mulVecLin_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [heq]
  refine Submodule.sum_mem _ (fun x _ => ?_)
  by_cases hx : C.deg x = 1
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  · rw [hw x hx, zero_smul]
    exact Submodule.zero_mem _

lemma toQ_cobdMap_mem_span (u : C.ι → ZMod 2) (hu : u ∈ C.degSubmodule (-1)) :
    C.toQ (C.cobdMap u) ∈ Submodule.span (ZMod 2) C.xChecks := by
  have heq : C.toQ (C.cobdMap u) = ∑ x, u x • C.toQ (C.cobdMap (C.basisVec x)) := by
    funext e
    simp only [toQ, cobdMap, basisVec, Matrix.mulVecLin_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [heq]
  refine Submodule.sum_mem _ (fun x _ => ?_)
  by_cases hx : C.deg x = -1
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  · rw [hu x hx, zero_smul]
    exact Submodule.zero_mem _

lemma MqT_mem_span (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    {z : C.Qubit → ZMod 2} (hz : z ∈ C.zChecks) :
    MqT C φ z ∈ Submodule.span (ZMod 2) C.zChecks := by
  obtain ⟨p, hp, rfl⟩ := hz
  have hw : (fun m => φ (m, p)) ∈ C.degSubmodule 1 := by
    intro m hm
    by_contra hne
    exact hm ((deg_eq_of_ne C φ hφ m p hne).trans hp)
  have heq : MqT C φ (C.toQ (C.bdMap (C.basisVec p))) = C.toQ (C.bdMap (fun m => φ (m, p))) := by
    funext e
    have h1 : MqT C φ (C.toQ (C.bdMap (C.basisVec p))) e =
        ∑ e' : C.Qubit, φ (e.1, e'.1) * C.bd e'.1 p := by
      simp only [MqT, toQ, bdMap, basisVec, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
        Matrix.col_apply, Matrix.transpose_apply]
    have h2 : C.toQ (C.bdMap (fun m => φ (m, p))) e = ∑ m, C.bd e.1 m * φ (m, p) := by
      simp only [toQ, bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [h1, h2, sum_qubit C (fun m => φ (e.1, m) * C.bd m p), ← cm_identity C φ hφ e.1 p]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases hm : C.deg m = 0
    · rw [if_pos hm]
      ring
    · rw [if_neg hm]
      have : φ (e.1, m) = 0 := by
        by_contra hne
        exact hm ((deg_eq_of_ne C φ hφ e.1 m hne).symm.trans e.2)
      rw [this, mul_zero]
  rw [heq]
  exact toQ_bdMap_mem_span C _ hw

lemma Mq_mem_span (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    {x : C.Qubit → ZMod 2} (hx : x ∈ C.xChecks) :
    Mq C φ x ∈ Submodule.span (ZMod 2) C.xChecks := by
  obtain ⟨v, hv, rfl⟩ := hx
  have hu : (fun m => φ (v, m)) ∈ C.degSubmodule (-1) := by
    intro m hm
    by_contra hne
    exact hm ((deg_eq_of_ne C φ hφ v m hne).symm.trans hv)
  have heq : Mq C φ (C.toQ (C.cobdMap (C.basisVec v))) = C.toQ (C.cobdMap (fun m => φ (v, m))) := by
    funext e'
    have h1 : Mq C φ (C.toQ (C.cobdMap (C.basisVec v))) e' =
        ∑ e : C.Qubit, φ (e.1, e'.1) * C.bd v e.1 := by
      simp only [Mq, toQ, cobdMap, basisVec, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
        Matrix.col_apply, Matrix.transpose_apply]
    have h2 : C.toQ (C.cobdMap (fun m => φ (v, m))) e' = ∑ m, C.bd m e'.1 * φ (v, m) := by
      simp only [toQ, cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
    rw [h1, h2, sum_qubit C (fun m => φ (m, e'.1) * C.bd v m), cm_identity C φ hφ v e'.1]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases hm : C.deg m = 0
    · rw [if_pos hm]
      ring
    · rw [if_neg hm]
      have : φ (m, e'.1) = 0 := by
        by_contra hne
        exact hm ((deg_eq_of_ne C φ hφ m e'.1 hne).trans e'.2)
      rw [this, mul_zero]
  rw [heq]
  exact toQ_cobdMap_mem_span C _ hu


/-! ### The code space -/

lemma permOp_mulVec {Q : Type} [Fintype Q] (f : Cfg Q → Cfg Q) (hf : ∀ y, f (f y) = y)
    (ψ : State Q) (y' : Cfg Q) : (permOp f *ᵥ ψ) y' = ψ (f y') := by
  simp only [permOp, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y')]
  · rw [hf, if_pos rfl, one_mul]
  · intro y _ hy
    have : ¬ y' = f y := by
      intro h
      apply hy
      rw [h, hf]
    rw [if_neg this, zero_mul]
  · simp

lemma permOp_mulVec_gen {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (f : Cfg Q → Cfg Q)
    (hf : ∀ y, f (f y) = y) (ψ : State Q) (y' : Cfg Q) :
    @Matrix.mulVec (Cfg Q) (Cfg Q) ℂ _ inst (permOp f) ψ y' = ψ (f y') := by
  simp only [permOp, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y')]
  · rw [hf, if_pos rfl, one_mul]
  · intro y _ hy
    have : ¬ y' = f y := by
      intro h
      apply hy
      rw [h, hf]
    rw [if_neg this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma zOp_mulVec {Q : Type} [Fintype Q] (b : Q → ZMod 2) (ψ : State Q) (y : Cfg Q) :
    (zOp b *ᵥ ψ) y = sgn2 (dot b y) * ψ y := by
  simp [zOp, Matrix.mulVec_diagonal]

lemma xOp_mulVec {Q : Type} [Fintype Q] (a : Q → ZMod 2) (ψ : State Q) (y : Cfg Q) :
    (xOp a *ᵥ ψ) y = ψ (y + a) := by
  rw [xOp_eq, permOp_mulVec _ (fun t => by
    show t + a + a = t
    rw [add_assoc, cfg_add_self, add_zero])]

lemma mem_codeSpaceOf {Q : Type} [Fintype Q] (Zc Xc : Set (Q → ZMod 2)) (ψ : State Q) :
    ψ ∈ codeSpaceOf Zc Xc ↔ (∀ z ∈ Zc, zOp z *ᵥ ψ = ψ) ∧ (∀ x ∈ Xc, xOp x *ᵥ ψ = ψ) := by
  simp [codeSpaceOf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

/-- The `Z`-type vectors `u` with `Z_u ψ = ψ`. -/
def SZ {Q : Type} [Fintype Q] (ψ : State Q) : Submodule (ZMod 2) (Q → ZMod 2) where
  carrier := {u | ∀ y, sgn2 (dot u y) * ψ y = ψ y}
  add_mem' := by
    intro u v hu hv y
    simp only [Set.mem_setOf_eq] at hu hv ⊢
    rw [dot_add_left, sgn2_add, mul_assoc, hv y, hu y]
  zero_mem' := by
    intro y
    simp [dot, sgn2]
  smul_mem' := by
    intro c u hu y
    rcases zmod2_cases c with rfl | rfl
    · simp [dot, sgn2]
    · simpa using hu y

/-- The `X`-type vectors `u` with `X_u ψ = ψ`. -/
def SX {Q : Type} [Fintype Q] (ψ : State Q) : Submodule (ZMod 2) (Q → ZMod 2) where
  carrier := {u | ∀ y, ψ (y + u) = ψ y}
  add_mem' := by
    intro u v hu hv y
    simp only [Set.mem_setOf_eq] at hu hv ⊢
    rw [← add_assoc, hv (y + u), hu y]
  zero_mem' := by
    intro y
    simp
  smul_mem' := by
    intro c u hu y
    rcases zmod2_cases c with rfl | rfl
    · simp
    · simpa using hu y

lemma mem_SZ {Q : Type} [Fintype Q] (ψ : State Q) (u : Q → ZMod 2) :
    u ∈ SZ ψ ↔ ∀ y, sgn2 (dot u y) * ψ y = ψ y := Iff.rfl

lemma mem_SX {Q : Type} [Fintype Q] (ψ : State Q) (u : Q → ZMod 2) :
    u ∈ SX ψ ↔ ∀ y, ψ (y + u) = ψ y := Iff.rfl

lemma part3 (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (hoff : BlockOffDiagonal C φ) : Preserves (vCNOT C φ) C.codeSpace := by
  intro ψ hψ
  rw [codeSpace, mem_codeSpaceOf] at hψ ⊢
  obtain ⟨hZ, hX⟩ := hψ
  have hZ' : ∀ z ∈ C.zChecks, z ∈ SZ ψ := by
    intro z hz
    rw [mem_SZ]
    intro y
    have := congrFun (hZ z hz) y
    rwa [zOp_mulVec] at this
  have hX' : ∀ x ∈ C.xChecks, x ∈ SX ψ := by
    intro x hx
    rw [mem_SX]
    intro y
    have := congrFun (hX x hx) y
    rwa [xOp_mulVec] at this
  have hSZ : Submodule.span (ZMod 2) C.zChecks ≤ SZ ψ := Submodule.span_le.mpr hZ'
  have hSX : Submodule.span (ZMod 2) C.xChecks ≤ SX ψ := Submodule.span_le.mpr hX'
  rw [vCNOT_eq]
  refine ⟨fun z hz => ?_, fun x hx => ?_⟩
  · funext y
    rw [zOp_mulVec, permOp_mulVec _ (Lq_Lq C φ hoff)]
    have h1 := (mem_SZ ψ z).mp (hZ' z hz) (Lq C φ y)
    have h2 := (mem_SZ ψ _).mp (hSZ (MqT_mem_span C φ hφ hz)) (Lq C φ y)
    have hdot : dot z (Lq C φ y) + dot (MqT C φ z) (Lq C φ y) = dot z y := by
      simp only [Lq, dot_add_right]
      rw [dot_Mq, ← dot_Mq C φ z (Mq C φ y), Mq_sq C φ hoff, dot_zero_right, add_zero,
        add_assoc, zmod2_add_self, add_zero]
    rw [← hdot, sgn2_add, mul_assoc, h2, h1]
  · funext y
    rw [xOp_mulVec, permOp_mulVec _ (Lq_Lq C φ hoff), permOp_mulVec _ (Lq_Lq C φ hoff)]
    have hL : Lq C φ (y + x) = (Lq C φ y + x) + Mq C φ x := by
      simp only [Lq, Mq_add]
      abel
    rw [hL, (mem_SX ψ _).mp (hSX (Mq_mem_span C φ hφ hx)) (Lq C φ y + x),
      (mem_SX ψ x).mp (hX' x hx) (Lq C φ y)]


/-! ### The logical action -/

/-- `φ` applied to a cochain of `C`. -/
def Fv (φ : (ihom C.dual C.dual).ι → ZMod 2) (v : C.ι → ZMod 2) : C.ι → ZMod 2 :=
  fun y => ∑ x : C.ι, φ (x, y) * v x

lemma logCNOT_eq (LB : LogicalBasis C) (φ : (ihom C.dual C.dual).ι → ZMod 2) (β α : Fin LB.k) :
    logCNOT LB LB φ β α = C.pair (Fv C φ (LB.xrep α)) (LB.zrep β) := by
  unfold logCNOT applyMap toMap Fv
  rfl

lemma F_add (φ : (ihom C.dual C.dual).ι → ZMod 2) (u v : C.ι → ZMod 2) :
    Fv C φ (u + v) = Fv C φ u + Fv C φ v := by
  funext y
  simp [Fv, mul_add, Finset.sum_add_distrib]

lemma F_sub (φ : (ihom C.dual C.dual).ι → ZMod 2) (u v : C.ι → ZMod 2) :
    Fv C φ (u - v) = Fv C φ u - Fv C φ v := by
  funext y
  simp [Fv, mul_sub, Finset.sum_sub_distrib]

lemma F_smul (φ : (ihom C.dual C.dual).ι → ZMod 2) (c : ZMod 2) (v : C.ι → ZMod 2) :
    Fv C φ (c • v) = c • Fv C φ v := by
  funext y
  simp [Fv, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma F_sum (φ : (ihom C.dual C.dual).ι → ZMod 2) {κ : Type} (s : Finset κ) (v : κ → C.ι → ZMod 2) :
    Fv C φ (∑ i ∈ s, v i) = ∑ i ∈ s, Fv C φ (v i) := by
  funext y
  simp only [Fv, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma F_cobd (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (v : C.ι → ZMod 2) : Fv C φ (C.cobdMap v) = C.cobdMap (Fv C φ v) := by
  funext y
  simp only [Fv, cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hL : ∑ x : C.ι, φ (x, y) * ∑ m : C.ι, C.bd m x * v m =
      ∑ m : C.ι, v m * ∑ x : C.ι, C.bd m x * φ (x, y) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun x _ => ?_))
    ring
  have hR : ∑ m : C.ι, C.bd m y * ∑ x : C.ι, φ (x, m) * v x =
      ∑ x : C.ι, v x * ∑ m : C.ι, C.bd x m * φ (m, y) := by
    have : ∀ x : C.ι, ∑ m : C.ι, C.bd x m * φ (m, y) = ∑ m : C.ι, C.bd m y * φ (x, m) :=
      fun x => (cm_identity C φ hφ x y).symm
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun x _ => ?_))
    ring
  rw [hL, hR]

lemma F_deg (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (j : ℤ) (v : C.ι → ZMod 2) (hv : v ∈ C.degSubmodule j) :
    Fv C φ v ∈ C.degSubmodule j := by
  intro y hy
  simp only [Fv]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases hφx : φ (x, y) = 0
  · rw [hφx, zero_mul]
  · have hxy := deg_eq_of_ne C φ hφ x y hφx
    have hvx : v x = 0 := hv x (by rw [hxy]; exact hy)
    rw [hvx, mul_zero]

lemma F_F (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (hoff : BlockOffDiagonal C φ) (v : C.ι → ZMod 2) (hv : v ∈ C.degSubmodule 0) :
    Fv C φ (Fv C φ v) = 0 := by
  obtain ⟨Ctrl, Targ, hdisj, hCT⟩ := hoff
  funext z
  simp only [Fv, Pi.zero_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun x _ => ?_))
  by_cases h1 : φ (y, z) = 0
  · rw [h1, zero_mul]
  by_cases h2 : φ (x, y) = 0
  · rw [h2, zero_mul, mul_zero]
  by_cases h3 : v x = 0
  · rw [h3, mul_zero, mul_zero]
  exfalso
  have hx : C.deg x = 0 := by
    by_contra hne
    exact h3 (hv x hne)
  have hy : C.deg y = 0 := (deg_eq_of_ne C φ hφ x y h2).symm.trans hx
  have hz : C.deg z = 0 := (deg_eq_of_ne C φ hφ y z h1).symm.trans hy
  have ht := (hCT ⟨x, hx⟩ ⟨y, hy⟩ h2).2
  have hc := (hCT ⟨y, hy⟩ ⟨z, hz⟩ h1).1
  exact Set.disjoint_left.mp hdisj hc ht

lemma ofQ_add (u v : C.Qubit → ZMod 2) : C.ofQ (u + v) = C.ofQ u + C.ofQ v := by
  funext x
  simp only [ofQ, Pi.add_apply]
  split_ifs <;> simp

lemma ofQ_mem (u : C.Qubit → ZMod 2) : C.ofQ u ∈ C.degSubmodule 0 := by
  intro x hx
  simp [ofQ, hx]

lemma ofQ_Mq (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (y : C.Qubit → ZMod 2) : C.ofQ (Mq C φ y) = Fv C φ (C.ofQ y) := by
  funext x'
  simp only [Fv]
  by_cases hx' : C.deg x' = 0
  · have hLHS : C.ofQ (Mq C φ y) x' = ∑ e : C.Qubit, φ (e.1, x') * C.ofQ y e.1 := by
      simp only [ofQ, dif_pos hx', Mq]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [dif_pos e.2]
    rw [hLHS, sum_qubit C (fun x : C.ι => φ (x, x') * C.ofQ y x)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : C.deg x = 0
    · rw [if_pos hx]
    · rw [if_neg hx, ofQ_mem C y x hx, mul_zero]
  · simp only [ofQ, dif_neg hx']
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hφx : φ (x, x') = 0
    · rw [hφx, zero_mul]
    · have hxx := deg_eq_of_ne C φ hφ x x' hφx
      have : ¬ C.deg x = 0 := by rw [hxx]; exact hx'
      rw [dif_neg this, mul_zero]


lemma F_zero (φ : (ihom C.dual C.dual).ι → ZMod 2) : Fv C φ 0 = 0 := by
  funext y
  simp [Fv]

lemma F_cocycle (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (v : C.ι → ZMod 2) (hv : v ∈ C.cocycles 0) : Fv C φ v ∈ C.cocycles 0 := by
  rw [cocycles, Submodule.mem_inf] at hv ⊢
  refine ⟨F_deg C φ hφ 0 v hv.1, ?_⟩
  have h2 := hv.2
  rw [LinearMap.mem_ker] at h2 ⊢
  rw [← F_cobd C φ hφ, h2, F_zero]

lemma F_cobound (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (b : C.ι → ZMod 2) (hb : b ∈ C.coboundaries 0) : Fv C φ b ∈ C.coboundaries 0 := by
  rw [coboundaries, Submodule.mem_inf] at hb ⊢
  refine ⟨F_deg C φ hφ 0 b hb.1, ?_⟩
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hb.2
  rw [F_cobd C φ hφ]
  exact LinearMap.mem_range_self _ _

lemma pair_cobd_cycle (b z : C.ι → ZMod 2) (hb : b ∈ C.coboundaries 0) (hz : z ∈ C.cycles 0) :
    C.pair b z = 0 := by
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hb).2
  have hz2 : C.bdMap z = 0 := (Submodule.mem_inf.mp hz).2
  have hm : ∀ m : C.ι, ∑ x : C.ι, C.bd m x * z x = 0 := fun m => by
    have := congrFun hz2 m
    simpa [bdMap, Matrix.mulVec, dotProduct] using this
  simp only [pair, cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  calc ∑ x : C.ι, (∑ m : C.ι, C.bd m x * v m) * z x
      = ∑ m : C.ι, v m * ∑ x : C.ι, C.bd m x * z x := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun x _ => ?_))
        ring
    _ = 0 := by simp [hm]

lemma pair_add_left (a b z : C.ι → ZMod 2) : C.pair (a + b) z = C.pair a z + C.pair b z := by
  simp [pair, add_mul, Finset.sum_add_distrib]

lemma pair_sum_smul_left {k : ℕ} (c : Fin k → ZMod 2) (x : Fin k → C.ι → ZMod 2)
    (z : C.ι → ZMod 2) : C.pair (∑ α, c α • x α) z = ∑ α, c α * C.pair (x α) z := by
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun e _ => ?_))
  ring

lemma cocycle_decomp (LB : LogicalBasis C) (c : C.ι → ZMod 2) (hc : c ∈ C.cocycles 0) :
    c - ∑ β, C.pair c (LB.zrep β) • LB.xrep β ∈ C.coboundaries 0 := by
  have hc' : c ∈ C.coboundaries 0 ⊔ Submodule.span (ZMod 2) (Set.range LB.xrep) := by
    rw [LB.x_span]
    exact hc
  obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp hc'
  obtain ⟨cc, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hw
  have hcoef : ∀ β, C.pair (b + ∑ α, cc α • LB.xrep α) (LB.zrep β) = cc β := by
    intro β
    rw [pair_add_left, pair_cobd_cycle C b _ hb (LB.zrep_mem β), zero_add, pair_sum_smul_left]
    simp only [LB.dual]
    simp
  simp only [hcoef]
  rw [add_sub_cancel_right]
  exact hb

lemma K1 (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (LB : LogicalBasis C) (s : Fin LB.k → ZMod 2) :
    Fv C φ (∑ α, s α • LB.xrep α) - ∑ β, (∑ α, logCNOT LB LB φ β α * s α) • LB.xrep β
      ∈ C.coboundaries 0 := by
  have heq : Fv C φ (∑ α, s α • LB.xrep α) - ∑ β, (∑ α, logCNOT LB LB φ β α * s α) • LB.xrep β =
      ∑ α, s α • (Fv C φ (LB.xrep α) - ∑ β, C.pair (Fv C φ (LB.xrep α)) (LB.zrep β) • LB.xrep β) := by
    rw [F_sum]
    simp only [F_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, logCNOT_eq,
      Finset.sum_smul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun α _ => ?_))
    rw [mul_comm]
  rw [heq]
  refine Submodule.sum_mem _ (fun α _ => Submodule.smul_mem _ _ ?_)
  exact cocycle_decomp C LB _ (F_cocycle C φ hφ _ (LB.xrep_mem α))

lemma key_equiv (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (hoff : BlockOffDiagonal C φ) (LB : LogicalBasis C) (s : Fin LB.k → ZMod 2)
    (y' : C.Qubit → ZMod 2) :
    (C.ofQ (Lq C φ y') - ∑ α, s α • LB.xrep α ∈ C.coboundaries 0) ↔
    (C.ofQ y' - ∑ α, (s + fun β => ∑ α, logCNOT LB LB φ β α * s α) α • LB.xrep α
      ∈ C.coboundaries 0) := by
  have hLq : C.ofQ (Lq C φ y') = C.ofQ y' + Fv C φ (C.ofQ y') := by
    rw [Lq, ofQ_add, ofQ_Mq C φ hφ]
  have hsum : ∑ α, (s + fun β => ∑ α, logCNOT LB LB φ β α * s α) α • LB.xrep α =
      ∑ α, s α • LB.xrep α + ∑ β, (∑ α, logCNOT LB LB φ β α * s α) • LB.xrep β := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [hLq, hsum]
  have hu0 : C.ofQ y' ∈ C.degSubmodule 0 := ofQ_mem C y'
  have hc0 : (∑ α, s α • LB.xrep α) ∈ C.degSubmodule 0 :=
    Submodule.sum_mem _ (fun α _ => Submodule.smul_mem _ _ (Submodule.mem_inf.mp (LB.xrep_mem α)).1)
  have hK1 := K1 C φ hφ LB s
  generalize C.ofQ y' = u at hu0 ⊢
  generalize (∑ α, s α • LB.xrep α) = c at hc0 hK1 ⊢
  generalize (∑ β, (∑ α, logCNOT LB LB φ β α * s α) • LB.xrep β) = d at hK1 ⊢
  have hFFu : Fv C φ (Fv C φ u) = 0 := F_F C φ hφ hoff u hu0
  have hFFc : Fv C φ (Fv C φ c) = 0 := F_F C φ hφ hoff c hc0
  have hB : ∀ b ∈ C.coboundaries 0, b + Fv C φ b ∈ C.coboundaries 0 :=
    fun b hb => add_mem hb (F_cobound C φ hφ b hb)
  have h2 : (2 : ZMod 2) = 0 := by decide
  constructor
  · intro h
    have h1 := hB _ h
    have eq : u - (c + d) = (u + Fv C φ u - c + Fv C φ (u + Fv C φ u - c)) + (Fv C φ c - d) := by
      rw [F_sub, F_add, hFFu]
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      linear_combination (-(Fv C φ u x)) * h2
    rw [eq]
    exact add_mem h1 hK1
  · intro h
    have hb : u - c - Fv C φ c ∈ C.coboundaries 0 := by
      have eq : u - c - Fv C φ c = (u - (c + d)) - (Fv C φ c - d) := by abel
      rw [eq]
      exact sub_mem h hK1
    have h1 := hB _ hb
    have eq : u + Fv C φ u - c = (u - c - Fv C φ c) + Fv C φ (u - c - Fv C φ c) := by
      rw [F_sub, F_sub, hFFc]
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      linear_combination (Fv C φ c x) * h2
    rw [eq]
    exact h1

lemma part4 (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (hoff : BlockOffDiagonal C φ) (LB : LogicalBasis C) (s : Fin LB.k → ZMod 2) :
    vCNOT C φ *ᵥ logState LB s = logState LB (s + fun β => ∑ α, logCNOT LB LB φ β α * s α) := by
  rw [vCNOT_eq]
  funext y'
  refine (permOp_mulVec_gen _ (Lq C φ) (Lq_Lq C φ hoff) (logState LB s) y').trans ?_
  unfold logState
  exact if_congr (key_equiv C φ hφ hoff LB s y') rfl rfl

end CMH28

/-- **Theorem III.28** (Intra-block logical CNOT gates), arXiv:2609.02999v1, p. 32 (restated
p. 60). -/
theorem solution (C : F2Complex) (hC : C.IsChainComplex) (LB : LogicalBasis C)
    (φ : (ihom C.dual C.dual).ι → ZMod 2) (hφ : φ ∈ (ihom C.dual C.dual).cycles 0)
    (hoff : BlockOffDiagonal C φ) :
    (∀ a : C.Qubit → ZMod 2,
      grpComm (vCNOT C φ) (xOp a) = xOp (fun e' => ∑ e : C.Qubit, φ (e.1, e'.1) * a e)) ∧
    (∀ b : C.Qubit → ZMod 2,
      grpComm (vCNOT C φ) (zOp b) = zOp (fun e => ∑ e' : C.Qubit, φ (e.1, e'.1) * b e')) ∧
    Preserves (vCNOT C φ) C.codeSpace ∧
    ∀ s : Fin LB.k → ZMod 2,
      vCNOT C φ *ᵥ logState LB s = logState LB (s + fun β => ∑ α, logCNOT LB LB φ β α * s α) :=
  ⟨CMH28.part1 C φ hoff, CMH28.part2 C φ hoff, CMH28.part3 C φ hφ hoff, CMH28.part4 C φ hφ hoff LB⟩
