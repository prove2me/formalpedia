-- Prove2me | solution 1 for AutLimits.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:17:10.322805+00:00
-- url     : https://prove2.me/submissions/96b02aad-3758-41a1-94d2-4952746d8fe9

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_c50c52dd

variable {Q : Type} [Fintype Q] [DecidableEq Q]

section MatLemmas

@[simp] lemma localMat_ll (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inl i) (Sum.inl j) = if i = j then V i 0 0 else 0 := rfl
@[simp] lemma localMat_lr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inl i) (Sum.inr j) = if i = j then V i 0 1 else 0 := rfl
@[simp] lemma localMat_rl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inr i) (Sum.inl j) = if i = j then V i 1 0 else 0 := rfl
@[simp] lemma localMat_rr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Q) :
    localMat V (Sum.inr i) (Sum.inr j) = if i = j then V i 1 1 else 0 := rfl

@[simp] lemma permMat_ll (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inl i) (Sum.inl j) = if π.symm i = j then 1 else 0 := by
  by_cases h : i = π j <;> simp [permMat, h, Equiv.symm_apply_eq]
@[simp] lemma permMat_lr (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inl i) (Sum.inr j) = 0 := by
  simp [permMat]
@[simp] lemma permMat_rl (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inr i) (Sum.inl j) = 0 := by
  simp [permMat]
@[simp] lemma permMat_rr (π : Equiv.Perm Q) (i j : Q) :
    permMat π (Sum.inr i) (Sum.inr j) = if π.symm i = j then 1 else 0 := by
  by_cases h : i = π j <;> simp [permMat, h, Equiv.symm_apply_eq]

lemma localMat_mul (V₁ V₂ : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    localMat V₁ * localMat V₂ = localMat (fun i => V₁ i * V₂ i) := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [mul_apply, Fintype.sum_sum_type, localMat_ll, localMat_lr, localMat_rl, localMat_rr,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] <;>
    split_ifs <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma permMat_mul (π₁ π₂ : Equiv.Perm Q) : permMat π₁ * permMat π₂ = permMat (π₁ * π₂) := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [mul_apply, Fintype.sum_sum_type, permMat_ll, permMat_lr, permMat_rl, permMat_rr,
      ite_mul, zero_mul, mul_zero, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const_zero, add_zero, zero_add, Equiv.Perm.mul_def, Equiv.symm_trans_apply] <;>
    exact if_congr Iff.rfl rfl rfl

lemma localMat_permMat (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (π : Equiv.Perm Q) :
    localMat V * permMat π = permMat π * localMat (fun i => V (π i)) := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [mul_apply, Fintype.sum_sum_type, localMat_ll, localMat_lr, localMat_rl, localMat_rr,
      permMat_ll, permMat_lr, permMat_rl, permMat_rr, ite_mul, zero_mul, mul_zero, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero, zero_add,
      Equiv.apply_symm_apply] <;>
    split_ifs <;> simp_all

lemma permMat_one : permMat (1 : Equiv.Perm Q) = 1 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp [one_apply, Equiv.Perm.one_symm] <;>
    exact if_congr Iff.rfl rfl rfl

lemma localMat_one : localMat (fun _ : Q => (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
  ext p q
  rcases p with i | i <;> rcases q with j | j <;> simp [one_apply]

end MatLemmas

section AutMatLemmas

lemma autMat_mul (π₁ π₂ : Equiv.Perm Q) (W₁ W₂ : Q → GL (Fin 2) (ZMod 2)) :
    autMat π₁ W₁ * autMat π₂ W₂ = autMat (π₁ * π₂) (fun i => W₁ (π₂ i) * W₂ i) := by
  simp only [autMat]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (localMat _) (permMat π₂), localMat_permMat,
    Matrix.mul_assoc, localMat_mul, ← Matrix.mul_assoc, permMat_mul]
  rfl

lemma autMat_apply (π : Equiv.Perm Q) (W : Q → GL (Fin 2) (ZMod 2)) (p q : Q ⊕ Q) :
    autMat π W p q = if π.symm (qubitOf p) = qubitOf q then
      (W (qubitOf q) : Matrix (Fin 2) (Fin 2) (ZMod 2)) (bitType p) (bitType q) else 0 := by
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [autMat, mul_apply, Fintype.sum_sum_type, localMat_ll, localMat_lr, localMat_rl,
      localMat_rr, permMat_ll, permMat_lr, permMat_rl, permMat_rr, ite_mul, zero_mul, mul_zero,
      one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero,
      zero_add, qubitOf, bitType, Sum.elim_inl, Sum.elim_inr, id] <;>
    split_ifs <;> simp_all

/-- A pair `(bit, qubit)` as an index of `Q ⊕ Q`. -/
def mk2 (x : Fin 2) (i : Q) : Q ⊕ Q := if x = 0 then Sum.inl i else Sum.inr i

omit [Fintype Q] [DecidableEq Q] in
lemma qubitOf_mk2 (x : Fin 2) (i : Q) : qubitOf (mk2 x i) = i := by
  unfold mk2; split_ifs <;> rfl

omit [Fintype Q] [DecidableEq Q] in
lemma bitType_mk2 (x : Fin 2) (i : Q) : bitType (mk2 x i) = x := by
  unfold mk2
  split_ifs with h
  · rw [h]; rfl
  · have : x = 1 := by fin_cases x <;> simp_all
    rw [this]; rfl

lemma autMat_inj {π π' : Equiv.Perm Q} {W W' : Q → GL (Fin 2) (ZMod 2)}
    (h : autMat π W = autMat π' W') : π = π' ∧ W = W' := by
  have hent : ∀ b (x y : Fin 2), (W b : Matrix (Fin 2) (Fin 2) (ZMod 2)) x y =
      if π'.symm (π b) = b then (W' b : Matrix (Fin 2) (Fin 2) (ZMod 2)) x y else 0 := by
    intro b x y
    have := congrFun (congrFun h (mk2 x (π b))) (mk2 y b)
    rw [autMat_apply, autMat_apply] at this
    simp only [qubitOf_mk2, bitType_mk2, Equiv.symm_apply_apply, if_true] at this
    exact this
  have hπ : ∀ b, π'.symm (π b) = b := by
    intro b
    by_contra hne
    have h0 : (W b : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
      ext x y
      rw [hent b x y, if_neg hne]
      rfl
    exact Units.ne_zero (W b) h0
  have hππ : π = π' := by
    ext b
    have := hπ b
    rw [Equiv.symm_apply_eq] at this
    exact this
  refine ⟨hππ, ?_⟩
  funext b
  apply Units.ext
  ext x y
  rw [hent b x y, if_pos (hπ b)]

lemma localMat_inv (V : Q → GL (Fin 2) (ZMod 2)) :
    (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))⁻¹ =
      localMat (fun i => (((V i)⁻¹ : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  apply Matrix.inv_eq_right_inv
  rw [localMat_mul]
  simp only [Units.mul_inv]
  exact localMat_one

lemma localMat_inv_mul (V : Q → GL (Fin 2) (ZMod 2)) :
    (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))⁻¹ *
      localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
  rw [localMat_inv, localMat_mul]
  simp only [Units.inv_mul]
  exact localMat_one

lemma conj_autMat (V : Q → GL (Fin 2) (ZMod 2)) (π : Equiv.Perm Q) (W : Q → GL (Fin 2) (ZMod 2)) :
    localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) * autMat π W *
      (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))⁻¹ =
      autMat π (fun i => V (π i) * W i * (V i)⁻¹) := by
  rw [localMat_inv, autMat, ← Matrix.mul_assoc, localMat_permMat, Matrix.mul_assoc,
    Matrix.mul_assoc, localMat_mul, localMat_mul, autMat]
  congr 2
  funext i
  simp only [Units.val_mul, Matrix.mul_assoc]

lemma autMat_one_fun (π : Equiv.Perm Q) : autMat π (fun _ => (1 : GL (Fin 2) (ZMod 2))) = permMat π := by
  rw [autMat]
  simp only [Units.val_one]
  rw [localMat_one, Matrix.mul_one]

end AutMatLemmas

section Decomp

/-- `g` is an automorphism gate `U_π ⊗ W`. -/
def Dec (g : Sp Q) : Prop :=
  ∃ (π : Equiv.Perm Q) (W : Q → GL (Fin 2) (ZMod 2)), toBMat g = autMat π W

open Classical in
noncomputable def piOf (g : Sp Q) : Equiv.Perm Q :=
  if h : Dec g then h.choose else 1

open Classical in
noncomputable def WOf (g : Sp Q) : Q → GL (Fin 2) (ZMod 2) :=
  if h : Dec g then h.choose_spec.choose else 1

lemma spec {g : Sp Q} (h : Dec g) : toBMat g = autMat (piOf g) (WOf g) := by
  simp only [piOf, WOf, dif_pos h]
  exact h.choose_spec.choose_spec

lemma uniq {g : Sp Q} {π : Equiv.Perm Q} {W : Q → GL (Fin 2) (ZMod 2)}
    (h : toBMat g = autMat π W) : piOf g = π ∧ WOf g = W :=
  autMat_inj ((spec ⟨π, W, h⟩).symm.trans h)

lemma toBMat_one' : toBMat (1 : Sp Q) = autMat 1 (fun _ => 1) := by
  rw [autMat_one_fun, permMat_one]
  rfl

lemma toBMat_mul' (g h : Sp Q) : toBMat (g * h) = toBMat g * toBMat h := rfl

lemma dec_one : Dec (1 : Sp Q) := ⟨1, fun _ => 1, toBMat_one'⟩

lemma dec_mul {g h : Sp Q} (hg : Dec g) (hh : Dec h) : Dec (g * h) :=
  ⟨_, _, by rw [toBMat_mul', spec hg, spec hh, autMat_mul]⟩

lemma piOf_mul {g h : Sp Q} (hg : Dec g) (hh : Dec h) : piOf (g * h) = piOf g * piOf h :=
  (uniq (by rw [toBMat_mul', spec hg, spec hh, autMat_mul])).1

lemma WOf_mul {g h : Sp Q} (hg : Dec g) (hh : Dec h) (i : Q) :
    WOf (g * h) i = WOf g (piOf h i) * WOf h i := by
  rw [(uniq (by rw [toBMat_mul', spec hg, spec hh, autMat_mul])).2]

lemma piOf_one : piOf (1 : Sp Q) = 1 := (uniq toBMat_one').1

lemma WOf_one : WOf (1 : Sp Q) = fun _ => 1 := (uniq toBMat_one').2

lemma toBMat_inv_of {g : Sp Q} (hg : Dec g) :
    toBMat g⁻¹ = autMat (piOf g)⁻¹ (fun i => (WOf g ((piOf g)⁻¹ i))⁻¹) := by
  have h1 : toBMat g * autMat (piOf g)⁻¹ (fun i => (WOf g ((piOf g)⁻¹ i))⁻¹) = 1 := by
    rw [spec hg, autMat_mul, mul_inv_cancel]
    simp only [mul_inv_cancel]
    rw [← toBMat_one']
    rfl
  have h2 : toBMat g⁻¹ * toBMat g = 1 := by
    rw [← toBMat_mul', inv_mul_cancel]
    rfl
  calc toBMat g⁻¹ = toBMat g⁻¹ * (toBMat g *
        autMat (piOf g)⁻¹ (fun i => (WOf g ((piOf g)⁻¹ i))⁻¹)) := by rw [h1, Matrix.mul_one]
    _ = autMat (piOf g)⁻¹ (fun i => (WOf g ((piOf g)⁻¹ i))⁻¹) := by
        rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

lemma dec_inv {g : Sp Q} (hg : Dec g) : Dec g⁻¹ := ⟨_, _, toBMat_inv_of hg⟩

end Decomp

section Symp

lemma symp_apply (u v : BVec Q) :
    symp u v = ∑ i, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i)) := by
  simp only [symp, sympForm, Matrix.toBilin'_apply, omegaMat, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, one_apply,
    mul_ite, mul_one, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_add_distrib]

lemma localMat_mulVec_inl (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (localMat V *ᵥ u) (Sum.inl i) = V i 0 0 * u (Sum.inl i) + V i 0 1 * u (Sum.inr i) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, localMat_ll, localMat_lr, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma localMat_mulVec_inr (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (u : BVec Q) (i : Q) :
    (localMat V *ᵥ u) (Sum.inr i) = V i 1 0 * u (Sum.inl i) + V i 1 1 * u (Sum.inr i) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, localMat_rl, localMat_rr, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma det_eq_one (A : GL (Fin 2) (ZMod 2)) :
    (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 1 := by
  rw [← Matrix.det_fin_two]
  have h : IsUnit (A : Matrix (Fin 2) (Fin 2) (ZMod 2)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  generalize (A : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = d at h
  fin_cases d
  · exact absurd h not_isUnit_zero
  · rfl

lemma symp_localMat (V : Q → GL (Fin 2) (ZMod 2)) (u v : BVec Q) :
    symp (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ u)
      (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ v) = symp u v := by
  rw [symp_apply, symp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [localMat_mulVec_inl, localMat_mulVec_inl, localMat_mulVec_inr, localMat_mulVec_inr]
  have hd := det_eq_one (V i)
  have h2 : (2 : ZMod 2) = 0 := rfl
  set a := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0
  set c := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1
  set b := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0
  set d := (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1
  set x := u (Sum.inl i)
  set z := u (Sum.inr i)
  set x' := v (Sum.inl i)
  set z' := v (Sum.inr i)
  linear_combination (x * z' + z * x') * hd +
    (a * b * x * x' + c * d * z * z' + b * c * (x * z' + z * x')) * h2

lemma toLin'_localMat_injective (V : Q → GL (Fin 2) (ZMod 2)) :
    Function.Injective (Matrix.toLin' (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))) := by
  intro x y hxy
  have := congrArg (fun w => (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))⁻¹ *ᵥ w) hxy
  simp only [Matrix.toLin'_apply, mulVec_mulVec, localMat_inv_mul, one_mulVec] at this
  exact this

/-- The deformed code `D C`. -/
noncomputable def codeD {k : ℕ} (C : StabilizerCode Q k) (V : Q → GL (Fin 2) (ZMod 2)) :
    StabilizerCode Q k where
  space := C.space.map (Matrix.toLin' (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)))))
  isotropic := by
    intro u hu v hv
    obtain ⟨u₀, hu₀, rfl⟩ := Submodule.mem_map.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Submodule.mem_map.mp hv
    simp only [Matrix.toLin'_apply]
    rw [symp_localMat]
    exact C.isotropic u₀ hu₀ v₀ hv₀
  finrank_add := by
    rw [← C.finrank_add]
    congr 1
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (toLin'_localMat_injective V) C.space)).symm
  one_le_k := C.one_le_k

/-- The transported logical basis `D L`. -/
noncomputable def basisD {k : ℕ} {C : StabilizerCode Q k} (L : LogicalBasis C)
    (V : Q → GL (Fin 2) (ZMod 2)) : LogicalBasis (codeD C V) where
  vec a := localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ L.vec a
  mem_perp a := by
    rw [sympPerp, LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    obtain ⟨u₀, hu₀, rfl⟩ := Submodule.mem_map.mp hu
    have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp (L.mem_perp a)) u₀ hu₀
    show symp _ _ = 0
    simp only [Matrix.toLin'_apply]
    rw [symp_localMat]
    exact h
  symp_vec a b := by
    rw [symp_localMat]
    exact L.symp_vec a b

end Symp

section Main

lemma GL2_pow_six (x : GL (Fin 2) (ZMod 2)) : x ^ 6 = 1 := by
  have hc : Nat.card (GL (Fin 2) (ZMod 2)) = 6 := by
    rw [Matrix.card_GL_field, ZMod.card]
    decide
  rw [← hc]
  exact pow_card_eq_one'

/-- The cocycle part: a suitable local Clifford conjugates every element of `Qg` to its
permutation part. -/
lemma exists_V (Qg : Subgroup (Sp Q)) (hdec : ∀ g ∈ Qg, Dec g)
    (hcop : Nat.Coprime (Nat.card Qg) 6) :
    ∃ V : Q → GL (Fin 2) (ZMod 2), ∀ g ∈ Qg, ∀ i, V (piOf g i) * WOf g i * (V i)⁻¹ = 1 := by
  have hpow : ∀ g ∈ Qg, g ^ Nat.card Qg = 1 := by
    intro g hg
    have := pow_card_eq_one' (G := Qg) (x := ⟨g, hg⟩)
    exact congrArg Subtype.val this
  -- stabilizers act trivially on the fibre
  have hstab : ∀ h ∈ Qg, ∀ r, piOf h r = r → WOf h r = 1 := by
    intro h hh r hr
    have hd := hdec h hh
    have key : ∀ n : ℕ, Dec (h ^ n) ∧ piOf (h ^ n) r = r ∧ WOf (h ^ n) r = (WOf h r) ^ n := by
      intro n
      induction n with
      | zero =>
        refine ⟨by rw [pow_zero]; exact dec_one, by rw [pow_zero, piOf_one]; rfl, ?_⟩
        rw [pow_zero, pow_zero, WOf_one]
      | succ n ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        refine ⟨by rw [pow_succ]; exact dec_mul h1 hd, ?_, ?_⟩
        · rw [pow_succ, piOf_mul h1 hd, Equiv.Perm.mul_apply, hr, h2]
        · rw [pow_succ, WOf_mul h1 hd, hr, h3, pow_succ]
    have hN := (key (Nat.card Qg)).2.2
    rw [hpow h hh, WOf_one] at hN
    exact (pow_eq_one_iff_of_coprime hcop).mp ⟨hN.symm, GL2_pow_six _⟩
  -- the fibre element depends only on the image point
  have horb : ∀ h ∈ Qg, ∀ h' ∈ Qg, ∀ r, piOf h r = piOf h' r → WOf h r = WOf h' r := by
    intro h hh h' hh' r hr
    have hk : h⁻¹ * h' ∈ Qg := Qg.mul_mem (Qg.inv_mem hh) hh'
    have hdh := hdec h hh
    have hdi := dec_inv hdh
    have hdh' := hdec h' hh'
    have hkr : piOf (h⁻¹ * h') r = r := by
      rw [piOf_mul hdi hdh', Equiv.Perm.mul_apply, ← hr, ← Equiv.Perm.mul_apply,
        ← piOf_mul hdi hdh, inv_mul_cancel, piOf_one, Equiv.Perm.one_apply]
    have hk1 := hstab _ hk r hkr
    have hh'eq : h' = h * (h⁻¹ * h') := by group
    calc WOf h r = WOf h r * WOf (h⁻¹ * h') r := by rw [hk1, mul_one]
      _ = WOf h (piOf (h⁻¹ * h') r) * WOf (h⁻¹ * h') r := by rw [hkr]
      _ = WOf (h * (h⁻¹ * h')) r := (WOf_mul hdh (dec_mul hdi hdh') r).symm
      _ = WOf h' r := by rw [← hh'eq]
  -- orbits
  let s : Setoid Q :=
    { r := fun i j => ∃ g ∈ Qg, piOf g j = i
      iseqv :=
        { refl := fun i => ⟨1, Qg.one_mem, by rw [piOf_one]; rfl⟩
          symm := fun {i j} h => by
            obtain ⟨g, hg, h⟩ := h
            refine ⟨g⁻¹, Qg.inv_mem hg, ?_⟩
            rw [← h, ← Equiv.Perm.mul_apply, ← piOf_mul (dec_inv (hdec g hg)) (hdec g hg),
              inv_mul_cancel, piOf_one]
            rfl
          trans := fun {i j l} h1 h2 => by
            obtain ⟨g, hg, h1⟩ := h1
            obtain ⟨g', hg', h2⟩ := h2
            refine ⟨g * g', Qg.mul_mem hg hg', ?_⟩
            rw [piOf_mul (hdec g hg) (hdec g' hg'), Equiv.Perm.mul_apply, h2, h1] } }
  let rep : Q → Q := fun i => (Quotient.mk s i).out
  have hrep : ∀ i, ∃ g ∈ Qg, piOf g (rep i) = i := fun i =>
    Quotient.exact (Quotient.out_eq (Quotient.mk s i)).symm
  have hrep_eq : ∀ g ∈ Qg, ∀ i, rep (piOf g i) = rep i := by
    intro g hg i
    have : Quotient.mk s (piOf g i) = Quotient.mk s i := Quotient.sound ⟨g, hg, rfl⟩
    show (Quotient.mk s (piOf g i)).out = (Quotient.mk s i).out
    rw [this]
  choose hOf hOf_mem hOf_spec using hrep
  refine ⟨fun i => (WOf (hOf i) (rep i))⁻¹, ?_⟩
  intro g hg i
  have hr : rep (piOf g i) = rep i := hrep_eq g hg i
  have h1a : piOf (hOf (piOf g i)) (rep i) = piOf g i := by
    rw [← hr]
    exact hOf_spec _
  have h1b : piOf (g * hOf i) (rep i) = piOf g i := by
    rw [piOf_mul (hdec g hg) (hdec _ (hOf_mem i)), Equiv.Perm.mul_apply, hOf_spec]
  have hW := horb _ (hOf_mem (piOf g i)) _ (Qg.mul_mem hg (hOf_mem i)) (rep i) (h1a.trans h1b.symm)
  rw [WOf_mul (hdec g hg) (hdec _ (hOf_mem i)), hOf_spec] at hW
  show (WOf (hOf (piOf g i)) (rep (piOf g i)))⁻¹ * WOf g i * ((WOf (hOf i) (rep i))⁻¹)⁻¹ = 1
  rw [hr, hW]
  group

end Main

end P2M_c50c52dd

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : StabilizerCode Q k)
    (L : LogicalBasis C) (Qg : Subgroup (Sp Q)) (hQ : Qg ≤ physAut C)
    (hcop : Nat.Coprime (Nat.card Qg) 6) :
    ∃ V : Q → GL (Fin 2) (ZMod 2),
      (∀ g ∈ Qg, ∀ (π : Equiv.Perm Q) (W : Q → GL (Fin 2) (ZMod 2)), toBMat g = autMat π W →
        localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) * toBMat g *
          (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))⁻¹ = permMat π) ∧
      ∃ (CD : StabilizerCode Q k) (LD : LogicalBasis CD),
        CD.space = C.space.map (Matrix.toLin' (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))) ∧
        (∀ a, LD.vec a = localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ L.vec a) ∧
        ∀ g ∈ Qg,
          Preserves CD (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) * toBMat g *
            (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))⁻¹) ∧
          logicalMat LD (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) * toBMat g *
            (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))⁻¹) =
            logicalMat L (toBMat g) := by
  have hcl : ∀ g ∈ Subgroup.closure {g : Sp Q | toBMat g ∈ autGates Q}, P2M_c50c52dd.Dec g := by
    intro g h1
    induction h1 using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨π, W, h⟩ := hx
      exact ⟨π, W, h⟩
    | one => exact P2M_c50c52dd.dec_one
    | mul x y _ _ hx hy => exact P2M_c50c52dd.dec_mul hx hy
    | inv x _ hx => exact P2M_c50c52dd.dec_inv hx
  have hdec : ∀ g ∈ Qg, P2M_c50c52dd.Dec g := fun g hg => hcl g (Subgroup.mem_inf.mp (hQ hg)).1
  obtain ⟨V, hV⟩ := P2M_c50c52dd.exists_V Qg hdec hcop
  have hDinv := P2M_c50c52dd.localMat_inv_mul V
  refine ⟨V, ?_, P2M_c50c52dd.codeD C V, P2M_c50c52dd.basisD L V, rfl, fun a => rfl,
    fun g hg => ⟨?_, ?_⟩⟩
  · intro g hg π W hgW
    obtain ⟨hπ, hW⟩ := P2M_c50c52dd.uniq hgW
    rw [hgW, P2M_c50c52dd.conj_autMat]
    have : (fun i => V (π i) * W i * (V i)⁻¹) = fun _ => 1 := by
      funext i
      rw [← hπ, ← hW]
      exact hV g hg i
    rw [this, P2M_c50c52dd.autMat_one_fun]
  · -- the conjugated gate preserves the deformed code
    have hstab : g • (C.space : Set (BVec Q)) = C.space :=
      MulAction.mem_stabilizer_iff.mp (Subgroup.mem_inf.mp (hQ hg)).2
    have hmap : C.space.map (Matrix.toLin' (toBMat g)) = C.space := by
      apply SetLike.coe_injective
      rw [Submodule.map_coe]
      exact hstab
    show (C.space.map (Matrix.toLin' (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)))))).map
      (Matrix.toLin' (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) * toBMat g *
        (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))))⁻¹)) =
      C.space.map (Matrix.toLin' (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)))))
    rw [← Submodule.map_comp, ← Matrix.toLin'_mul, Matrix.mul_assoc, hDinv, Matrix.mul_one,
      Matrix.toLin'_mul, Submodule.map_comp, hmap]
  · ext a b
    simp only [logicalMat, of_apply, P2M_c50c52dd.basisD]
    rw [mulVec_mulVec, Matrix.mul_assoc, hDinv, Matrix.mul_one, ← mulVec_mulVec,
      P2M_c50c52dd.symp_localMat]

