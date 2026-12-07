-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.claim_4_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:54:29.64022+00:00
-- url     : https://prove2.me/submissions/fa60f3d0-d954-4378-a297-131becf91619

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor

set_option autoImplicit false

namespace LabelSymmetricCollision215.Collision
attribute [local instance] Classical.propDecidable

theorem lsc48_mat_apply {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) (v : H κ)
    (a : ι) : mat m v a = ∑ b, m a b * v b := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

section
variable (N s : ℕ) [NeZero N]

/-- Vectors all of whose one-coordinate marginal sums vanish. -/
def lsc48Marg : Submodule ℂ (H (Tuple N s)) where
  carrier := {v | ∀ (r : Fin s) (x : Tuple N s), ∑ a, v (Function.update x r a) = 0}
  add_mem' := by
    intro v w hv hw r x
    simp only [PiLp.add_apply, Finset.sum_add_distrib, hv r x, hw r x, add_zero]
  zero_mem' := by intro r x; simp
  smul_mem' := by
    intro c v hv r x
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv r x, mul_zero]

/-- Vectors vanishing off injective tuples. -/
def lsc48Free : Submodule ℂ (H (Tuple N s)) where
  carrier := {v | ∀ x : Tuple N s, ¬ Function.Injective x → v x = 0}
  add_mem' := by
    intro v w hv hw x hx
    simp [hv x hx, hw x hx]
  zero_mem' := by intro x _; simp
  smul_mem' := by
    intro c v hv x hx
    simp [hv x hx]

end

section
variable {N : ℕ} [NeZero N]

theorem lsc48_zeroSum (u : H (ZMod N)) : u ∈ zeroSum N ↔ ∑ a, u a = 0 := by
  have hs : (Real.sqrt N : ℂ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  simp only [zeroSum, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h
    have h1 := congrArg (fun w : H Unit => w ()) h
    erw [lsc48_mat_apply] at h1
    rw [← Finset.mul_sum] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by simpa using hs)
  · intro h
    ext t
    erw [lsc48_mat_apply]
    rw [← Finset.mul_sum, h, mul_zero]
    rfl

end

section
variable {N s : ℕ} [NeZero N]

theorem lsc48_wT_le : wTensor N s ≤ lsc48Marg N s := by
  apply Submodule.span_le.2
  rintro v ⟨u, hu, rfl⟩ r x
  have e : ∀ a : ZMod N,
      ∏ r', u r' (Function.update x r a r') =
      u r a * ∏ r' ∈ Finset.univ.erase r, u r' (x r') := by
    intro a
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun r' hr' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
  show ∑ a, ∏ r', u r' (Function.update x r a r') = 0
  simp only [e]
  rw [← Finset.sum_mul, (lsc48_zeroSum (u r)).1 (hu r), zero_mul]

/-- The kernel products. -/
noncomputable def lsc48G (R : Finset (Fin s)) (y x : Tuple N s) : ℂ :=
  ∏ r, if r ∈ R then ((if y r = x r then 1 else 0) - 1 / (N : ℂ))
    else (if y r = x r then 1 else 0)

theorem lsc48_G_step (R : Finset (Fin s)) (r0 : Fin s) (hr0 : r0 ∉ R) (y x : Tuple N s) :
    lsc48G (insert r0 R) y x =
      lsc48G R y x - 1 / (N : ℂ) * ∑ a, lsc48G R y (Function.update x r0 a) := by
  set P := ∏ r ∈ Finset.univ.erase r0, (if r ∈ R then ((if y r = x r then (1 : ℂ) else 0) - 1 / (N : ℂ))
    else (if y r = x r then 1 else 0)) with hP
  have h1 : lsc48G (insert r0 R) y x =
      ((if y r0 = x r0 then 1 else 0) - 1 / (N : ℂ)) * P := by
    unfold lsc48G
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0), if_pos (Finset.mem_insert_self _ _)]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    have hne := Finset.ne_of_mem_erase hr
    simp only [Finset.mem_insert, hne, false_or]
  have h2 : ∀ a, lsc48G R y (Function.update x r0 a) = (if y r0 = a then 1 else 0) * P := by
    intro a
    unfold lsc48G
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0), if_neg hr0,
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  have h3 : lsc48G R y x = (if y r0 = x r0 then 1 else 0) * P := by
    have := h2 (x r0)
    rwa [Function.update_eq_self] at this
  rw [h1, h3]
  simp only [h2, ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem lsc48_expand (v : H (Tuple N s)) (hv : v ∈ lsc48Marg N s) (R : Finset (Fin s))
    (x : Tuple N s) : ∑ y, v y * lsc48G R y x = v x := by
  induction R using Finset.induction_on generalizing x with
  | empty =>
    have : ∀ y, lsc48G (∅ : Finset (Fin s)) y x = if y = x then 1 else 0 := by
      intro y
      unfold lsc48G
      simp only [Finset.notMem_empty, if_false]
      rw [Finset.prod_boole]
      congr 1
      apply propext
      constructor
      · intro h; funext r; exact h r (Finset.mem_univ r)
      · rintro rfl; simp
    simp [this]
  | insert r0 R hr0 ih =>
    simp only [lsc48_G_step R r0 hr0, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [ih x]
    have : ∑ y, ∑ a, v y * (1 / (N : ℂ) * lsc48G R y (Function.update x r0 a)) =
        1 / (N : ℂ) * ∑ a, v (Function.update x r0 a) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← ih (Function.update x r0 a), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [this, hv r0 x, mul_zero, sub_zero]

theorem lsc48_marg_le : lsc48Marg N s ≤ wTensor N s := by
  intro v hv
  let u : Tuple N s → Fin s → H (ZMod N) := fun y r =>
    WithLp.toLp 2 (fun a => (if y r = a then 1 else 0) - 1 / (N : ℂ))
  have hu : ∀ y r, u y r ∈ zeroSum N := by
    intro y r
    rw [lsc48_zeroSum]
    show ∑ a, ((if y r = a then (1 : ℂ) else 0) - 1 / (N : ℂ)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
    ring
  let g : Tuple N s → H (Tuple N s) := fun y =>
    WithLp.toLp 2 (fun x => ∏ r, u y r (x r))
  have hg : ∀ y, g y ∈ wTensor N s := fun y =>
    Submodule.subset_span ⟨u y, hu y, rfl⟩
  have hvg : v = ∑ y, v y • g y := by
    ext x
    rw [← lsc48_expand v hv Finset.univ x]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    simp [lsc48G, g, u]
  rw [hvg]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hg y)

theorem lsc48_wT_eq : wTensor N s = lsc48Marg N s :=
  le_antisymm lsc48_wT_le lsc48_marg_le

theorem lsc48_free_eq : freeTensor N s = lsc48Free N s := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro v ⟨y, rfl⟩ x hx
    simp only [basis, PiLp.toLp_apply]
    rw [if_neg]
    rintro rfl; exact hx y.2
  · intro v hv
    have : v = ∑ y : InjectiveTuple N s, v y.val • basis y.val := by
      ext x
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, basis]
      by_cases hx : Function.Injective x
      · rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp
        · intro b _ hb
          rw [if_neg, mul_zero]
          intro h; exact hb (Subtype.ext h.symm)
        · simp
      · rw [hv x hx]
        refine (Finset.sum_eq_zero fun y _ => ?_).symm
        rw [if_neg, mul_zero]
        rintro rfl; exact hx y.2
    rw [this]
    exact Submodule.sum_mem _ fun y _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)

theorem lsc48_emb_apply (w : H (InjectiveTuple N s)) (x : Tuple N s) :
    injectiveEmbedding N s w x = if h : Function.Injective x then w ⟨x, h⟩ else 0 := by
  rw [injectiveEmbedding]
  erw [lsc48_mat_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨x, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg, zero_mul]
      intro hx; exact hb (Subtype.ext hx.symm)
    · simp
  · refine Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg, zero_mul]
    rintro rfl; exact h z.2

/-- Sum over tuples agreeing with `x` off `r`. -/
theorem lsc48_sum_off (r : Fin s) (x : Tuple N s) (f : Tuple N s → ℂ) :
    ∑ y : Tuple N s, (if ∀ j : {j : Fin s // j ≠ r}, x j.val = y j.val then f y else 0) =
      ∑ a, f (Function.update x r a) := by
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun y : Tuple N s => ∀ j : {j : Fin s // j ≠ r}, x j.val = y j.val) =
      Finset.univ.image (Function.update x r) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨y r, ?_⟩
      funext j
      by_cases hj : j = r
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact h ⟨j, hj⟩
    · rintro ⟨a, rfl⟩ j
      rw [Function.update_of_ne j.2]
  rw [hset, Finset.sum_image]
  intro a _ b _ hab
  have := congrFun hab r
  simpa using this

theorem lsc48_sum_inj (g : InjectiveTuple N s → ℂ) :
    ∑ y, g y = ∑ y : Tuple N s, (if h : Function.Injective y then g ⟨y, h⟩ else 0) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y : Tuple N s => Function.Injective y)
    (fun y => if h : Function.Injective y then g ⟨y, h⟩ else 0)]
  have h2 : ∑ i : {y : Tuple N s // ¬ Function.Injective y},
      (if h : Function.Injective i.val then g ⟨i.val, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => dif_neg i.2
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]

/-- Deletion coordinates as marginal sums of the zero extension. -/
theorem lsc48_del_apply (w : H (InjectiveTuple N s)) (z : Deleted N s) (x : Tuple N s)
    (hx : ∀ j : {j : Fin s // j ≠ z.1}, x j.val = z.2.val j) :
    deletion N s w z = ∑ a, injectiveEmbedding N s w (Function.update x z.1 a) := by
  rw [deletion]
  erw [lsc48_mat_apply]
  rw [lsc48_sum_inj]
  simp only [lsc48_emb_apply]
  rw [← lsc48_sum_off z.1 x (fun y => if h : Function.Injective y then w ⟨y, h⟩ else 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hc : (∀ j : {j : Fin s // j ≠ z.1}, z.2.val j = y j.val) ↔
      (∀ j : {j : Fin s // j ≠ z.1}, x j.val = y j.val) := by
    simp only [hx]
  by_cases hy : Function.Injective y
  · rw [dif_pos hy]
    by_cases h : ∀ j : {j : Fin s // j ≠ z.1}, x j.val = y j.val
    · rw [if_pos h, dif_pos hy, if_pos (hc.2 h), one_mul]
    · rw [if_neg h, if_neg (fun h' => h (hc.1 h')), zero_mul]
  · rw [dif_neg hy]
    split_ifs <;> simp [hy]

end

end LabelSymmetricCollision215.Collision

open LabelSymmetricCollision215.Collision in
/-- Magniez–Zur, Claim 4.8, PDF 25 / printed 23. -/
theorem solution (N s : ℕ) [NeZero N] (hs : 1 ≤ s) :
    Submodule.map (injectiveEmbedding N s).toLinearMap (deletion N s).toLinearMap.ker =
      intersection N s := by
  classical
  unfold intersection
  rw [lsc48_free_eq, lsc48_wT_eq]
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : deletion N s w = 0 := hw
    refine ⟨fun x hx => ?_, fun r x => ?_⟩
    · show injectiveEmbedding N s w x = 0
      rw [lsc48_emb_apply, dif_neg hx]
    · show ∑ a, injectiveEmbedding N s w (Function.update x r a) = 0
      by_cases hinj : Function.Injective (fun j : {j : Fin s // j ≠ r} => x j.val)
      · let z : Deleted N s := ⟨r, ⟨fun j => x j.val, hinj⟩⟩
        rw [← lsc48_del_apply w z x (fun j => rfl), hw']
        rfl
      · refine Finset.sum_eq_zero fun a _ => ?_
        rw [lsc48_emb_apply, dif_neg]
        intro h
        apply hinj
        intro i j hij
        apply Subtype.ext
        apply h
        simp only [Function.update_of_ne i.2, Function.update_of_ne j.2]
        exact hij
  · rintro v ⟨hvF, hvM⟩
    let w : H (InjectiveTuple N s) := WithLp.toLp 2 (fun y => v y.val)
    have hemb : injectiveEmbedding N s w = v := by
      ext x
      rw [lsc48_emb_apply]
      split_ifs with h
      · rfl
      · exact (hvF x h).symm
    refine ⟨w, ?_, hemb⟩
    show deletion N s w = 0
    ext z
    let x : Tuple N s := fun j => if h : j = z.1 then 0 else z.2.val ⟨j, h⟩
    rw [lsc48_del_apply w z x (fun j => by simp [x, j.2]), hemb]
    exact hvM z.1 x

#print axioms solution
