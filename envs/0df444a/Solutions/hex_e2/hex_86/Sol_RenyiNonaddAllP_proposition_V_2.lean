-- Prove2me | solution 1 for RenyiNonaddAllP.proposition_V_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:50:35.901217+00:00
-- url     : https://prove2.me/submissions/fdcfa48e-3a59-47d0-b1b1-38e3f0deeddd

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

open RenyiNonaddAllP
open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

namespace PV2

variable {k r : ℕ}

/-- The product vector `v_{j₁} ⊗ ⋯ ⊗ v_{j_r}`. -/
def tens (v : Fin k → Fin k → ℂ) (j : Fin r → Fin k) : (Fin r → Fin k) → ℂ :=
  fun y => ∏ m, v (j m) (y m)

/-- The sign of a permutation as a complex number. -/
def sg (π : Equiv.Perm (Fin r)) : ℂ := ((Equiv.Perm.sign π : ℤ) : ℂ)

lemma sg_mul_self (π : Equiv.Perm (Fin r)) : sg π * sg π = 1 := by
  unfold sg
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

lemma sg_mul (π σ : Equiv.Perm (Fin r)) : sg (π * σ) = sg π * sg σ := by
  unfold sg
  rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]

lemma sg_inv (π : Equiv.Perm (Fin r)) : sg π⁻¹ = sg π := by
  unfold sg
  rw [Equiv.Perm.sign_inv]

lemma star_sg (π : Equiv.Perm (Fin r)) : star (sg π) = sg π := by
  unfold sg
  exact star_intCast _

lemma tens_inner (v : Fin k → Fin k → ℂ)
    (hv : ∀ i j, ∑ l, star (v i l) * v j l = if i = j then 1 else 0)
    (j j' : Fin r → Fin k) :
    star (tens v j) ⬝ᵥ tens v j' = if j = j' then 1 else 0 := by
  have h1 : star (tens v j) ⬝ᵥ tens v j' =
      ∑ y : Fin r → Fin k, ∏ m, (star (v (j m) (y m)) * v (j' m) (y m)) := by
    simp only [dotProduct, tens, Pi.star_apply, star_prod, Finset.prod_mul_distrib]
  rw [h1]
  have h2 : ∑ y : Fin r → Fin k, ∏ m, (star (v (j m) (y m)) * v (j' m) (y m)) =
      ∏ m, ∑ b, star (v (j m) b) * v (j' m) b := by
    rw [Finset.prod_univ_sum]
    simp [Fintype.piFinset_univ]
  rw [h2]
  simp only [hv]
  rw [Finset.prod_boole]
  simp [funext_iff]

lemma permOp_mulVec (π : Equiv.Perm (Fin r)) (w : (Fin r → Fin k) → ℂ) :
    permOp k r π *ᵥ w = fun y => w (y ∘ π) := by
  funext y
  simp only [mulVec, dotProduct, permOp]
  rw [Finset.sum_eq_single (y ∘ π)]
  · have : y = (y ∘ π) ∘ π.symm := by funext m; simp
    rw [if_pos this, one_mul]
  · intro j _ hj
    rw [if_neg, zero_mul]
    intro h
    apply hj
    rw [h]
    funext m
    simp
  · simp

lemma tens_comp (v : Fin k → Fin k → ℂ) (j : Fin r → Fin k) (π : Equiv.Perm (Fin r))
    (y : Fin r → Fin k) : tens v j (y ∘ π) = tens v (j ∘ π.symm) y := by
  have := Equiv.prod_comp π (fun m => v (j (π.symm m)) (y m))
  simp only [Equiv.symm_apply_apply] at this
  simpa [tens, Function.comp] using this

/-- `Π *ᵥ (v_{j₁} ⊗ ⋯ ⊗ v_{j_r}) = (1/r!) Σ_π sgn π (v_{j ∘ π⁻¹})`. -/
lemma proj_tens (v : Fin k → Fin k → ℂ) (j : Fin r → Fin k) :
    antisymProj k r *ᵥ tens v j =
      ((r.factorial : ℂ))⁻¹ • ∑ π : Equiv.Perm (Fin r), sg π • tens v (j ∘ π.symm) := by
  unfold antisymProj
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  congr 1
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [Matrix.smul_mulVec, permOp_mulVec]
  congr 1
  funext y
  exact tens_comp v j π y

/-- For a non-injective `j` the alternating sum vanishes. -/
lemma alt_eq_zero (v : Fin k → Fin k → ℂ) (j : Fin r → Fin k) (hj : ¬ Function.Injective j) :
    ∑ π : Equiv.Perm (Fin r), sg π • tens v (j ∘ π.symm) = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, j a = j b ∧ a ≠ b := by
    simp only [Function.Injective, not_forall] at hj
    obtain ⟨a, b, h1, h2⟩ := hj
    exact ⟨a, b, h1, h2⟩
  set τ := Equiv.swap a b with hτ
  have hjτ : ∀ m, j (τ m) = j m := by
    intro m
    rcases eq_or_ne m a with rfl | h1
    · rw [hτ, Equiv.swap_apply_left, hab]
    · rcases eq_or_ne m b with rfl | h2
      · rw [hτ, Equiv.swap_apply_right, hab]
      · rw [hτ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  set S := ∑ π : Equiv.Perm (Fin r), sg π • tens v (j ∘ π.symm) with hS
  have hSS : S = -S := by
    conv_lhs => rw [hS, ← Equiv.sum_comp (Equiv.mulRight τ)]
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    have h1 : sg ((Equiv.mulRight τ) π) = - sg π := by
      rw [Equiv.coe_mulRight, sg_mul]
      unfold sg
      rw [Equiv.Perm.sign_swap hne]
      simp
    have h2 : j ∘ ⇑((Equiv.mulRight τ) π).symm = j ∘ ⇑π.symm := by
      funext m
      simp only [Equiv.coe_mulRight, Function.comp]
      rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, ← hτ, hjτ]
    rw [h1, h2, neg_smul]
  have h2S : (2 : ℂ) • S = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hSS]
    exact add_neg_cancel S
  exact (smul_eq_zero.mp h2S).resolve_left (by norm_num)

/-- An injective `j` is `e_I ∘ σ` for its image `I`. -/
lemma inj_decomp (j : Fin r → Fin k) (hj : Function.Injective j) :
    ∃ (I : Finset (Fin k)) (hI : I.card = r) (σ : Equiv.Perm (Fin r)),
      j = (I.orderEmbOfFin hI) ∘ σ := by
  set I := Finset.univ.image j with hIdef
  have hI : I.card = r := by
    rw [hIdef, Finset.card_image_of_injective _ hj]
    simp
  have hmem : ∀ m, j m ∈ I := fun m => Finset.mem_image_of_mem j (Finset.mem_univ m)
  let f : Fin r → Fin r := fun m => (I.orderIsoOfFin hI).symm ⟨j m, hmem m⟩
  have hf : ∀ m, I.orderEmbOfFin hI (f m) = j m := by
    intro m
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [f]
  have finj : Function.Injective f := by
    intro a b hab
    apply hj
    rw [← hf a, ← hf b, hab]
  refine ⟨I, hI, Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), ?_⟩
  funext m
  exact (hf m).symm

lemma image_emb_comp (I : Finset (Fin k)) (hI : I.card = r) (ρ : Equiv.Perm (Fin r)) :
    Finset.univ.image ((I.orderEmbOfFin hI) ∘ ρ) = I := by
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Function.Surjective.range_comp ρ.surjective, Finset.range_orderEmbOfFin]

lemma emb_comp_eq_iff (I J : Finset (Fin k)) (hI : I.card = r) (hJ : J.card = r)
    (ρ σ : Equiv.Perm (Fin r)) :
    (J.orderEmbOfFin hJ) ∘ ρ = (I.orderEmbOfFin hI) ∘ σ ↔ J = I ∧ ρ = σ := by
  constructor
  · intro h
    have hJI : J = I := by
      rw [← image_emb_comp J hJ ρ, ← image_emb_comp I hI σ, h]
    subst hJI
    refine ⟨rfl, ?_⟩
    ext m
    have := congrFun h m
    simp only [Function.comp] at this
    exact congrArg Fin.val ((J.orderEmbOfFin hJ).injective this)
  · rintro ⟨rfl, rfl⟩
    rfl

lemma emb_comp_injective (I : Finset (Fin k)) (hI : I.card = r) (ρ : Equiv.Perm (Fin r)) :
    Function.Injective ((I.orderEmbOfFin hI) ∘ ρ) :=
  (I.orderEmbOfFin hI).injective.comp ρ.injective

/-- The Slater vector as a combination of product vectors. -/
lemma slater_eq (v : Fin k → Fin k → ℂ) (I : Finset (Fin k)) (hI : I.card = r) :
    slater v I hI = ((Real.sqrt (r.factorial : ℝ) : ℂ))⁻¹ •
      ∑ ρ : Equiv.Perm (Fin r), sg ρ • tens v ((I.orderEmbOfFin hI) ∘ ρ) := by
  funext y
  simp only [slater, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sg, tens, Function.comp]

lemma star_sqrt_inv (r : ℕ) :
    star (((Real.sqrt (r.factorial : ℝ) : ℂ))⁻¹) = ((Real.sqrt (r.factorial : ℝ) : ℂ))⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

lemma sqrt_fact_sq (r : ℕ) :
    ((Real.sqrt (r.factorial : ℝ) : ℂ))⁻¹ * ((Real.sqrt (r.factorial : ℝ) : ℂ))⁻¹ =
      ((r.factorial : ℂ))⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp

lemma sqrt_fact_ne (r : ℕ) : ((Real.sqrt (r.factorial : ℝ) : ℂ)) ≠ 0 := by
  have : 0 < Real.sqrt (r.factorial : ℝ) := Real.sqrt_pos.mpr (by positivity)
  exact_mod_cast this.ne'

/-- `⟨v^asym_J, w⟩` expanded. -/
lemma inner_slater (v : Fin k → Fin k → ℂ) (J : Finset (Fin k)) (hJ : J.card = r)
    (w : (Fin r → Fin k) → ℂ) :
    star (slater v J hJ) ⬝ᵥ w = ((Real.sqrt (r.factorial : ℝ) : ℂ))⁻¹ *
      ∑ ρ : Equiv.Perm (Fin r), sg ρ * (star (tens v ((J.orderEmbOfFin hJ) ∘ ρ)) ⬝ᵥ w) := by
  rw [slater_eq, star_smul, star_sum, smul_dotProduct, sum_dotProduct, smul_eq_mul,
    star_sqrt_inv]
  congr 1
  refine Finset.sum_congr rfl (fun ρ _ => ?_)
  rw [star_smul, smul_dotProduct, smul_eq_mul, star_sg]

lemma inner_slater_tens_emb (v : Fin k → Fin k → ℂ)
    (hv : ∀ i j, ∑ l, star (v i l) * v j l = if i = j then 1 else 0)
    (I J : Finset (Fin k)) (hI : I.card = r) (hJ : J.card = r) (σ : Equiv.Perm (Fin r)) :
    star (slater v J hJ) ⬝ᵥ tens v ((I.orderEmbOfFin hI) ∘ σ) =
      if J = I then sg σ * ((Real.sqrt (r.factorial : ℝ) : ℂ))⁻¹ else 0 := by
  rw [inner_slater]
  simp only [tens_inner v hv, emb_comp_eq_iff I J hI hJ]
  by_cases hJI : J = I
  · simp only [hJI, true_and, if_true]
    rw [Finset.sum_eq_single σ]
    · simp [mul_comm]
    · intro ρ _ hρ; simp [hρ]
    · simp
  · simp [hJI]

lemma inner_slater_tens_noninj (v : Fin k → Fin k → ℂ)
    (hv : ∀ i j, ∑ l, star (v i l) * v j l = if i = j then 1 else 0)
    (J : Finset (Fin k)) (hJ : J.card = r) (j : Fin r → Fin k) (hj : ¬ Function.Injective j) :
    star (slater v J hJ) ⬝ᵥ tens v j = 0 := by
  rw [inner_slater]
  simp only [tens_inner v hv]
  have : ∀ ρ : Equiv.Perm (Fin r), (J.orderEmbOfFin hJ) ∘ ρ ≠ j := by
    intro ρ h
    exact hj (h ▸ emb_comp_injective J hJ ρ)
  simp [this]

/-- `Π *ᵥ v_{e_I ∘ σ} = (sgn σ / √r!) v^asym_I`. -/
lemma proj_tens_emb (v : Fin k → Fin k → ℂ) (I : Finset (Fin k)) (hI : I.card = r)
    (σ : Equiv.Perm (Fin r)) :
    antisymProj k r *ᵥ tens v ((I.orderEmbOfFin hI) ∘ σ) =
      (sg σ * ((Real.sqrt (r.factorial : ℝ) : ℂ))⁻¹) • slater v I hI := by
  rw [proj_tens, slater_eq]
  have hsum : ∑ π : Equiv.Perm (Fin r), sg π • tens v (((I.orderEmbOfFin hI) ∘ σ) ∘ π.symm) =
      sg σ • ∑ ρ : Equiv.Perm (Fin r), sg ρ • tens v ((I.orderEmbOfFin hI) ∘ ρ) := by
    rw [← Equiv.sum_comp ((Equiv.inv (Equiv.Perm (Fin r))).trans (Equiv.mulRight σ)),
      Finset.smul_sum]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    have h1 : ((Equiv.inv (Equiv.Perm (Fin r))).trans (Equiv.mulRight σ)) ρ = ρ⁻¹ * σ := rfl
    have h2 : ((I.orderEmbOfFin hI) ∘ σ) ∘ ⇑(ρ⁻¹ * σ).symm = (I.orderEmbOfFin hI) ∘ ρ := by
      funext m
      simp only [Function.comp]
      congr 1
      rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]
      simp [Equiv.Perm.inv_def]
    rw [h1, h2, sg_mul, sg_inv, smul_smul, mul_comm]
  rw [hsum, smul_smul, smul_smul, mul_assoc, sqrt_fact_sq, mul_comm]

/-- `X ⊗ I` on a product vector. -/
lemma firstLeg_tens {r' : ℕ} (v : Fin k → Fin k → ℂ) (lam : Fin k → ℝ) (X : Matrix (Fin k) (Fin k) ℂ)
    (hXv : ∀ a, X *ᵥ v a = (lam a : ℂ) • v a) (j : Fin (r' + 1) → Fin k) :
    firstLeg (r' + 1) X *ᵥ tens v j = (lam (j 0) : ℂ) • tens v j := by
  funext y
  simp only [mulVec, dotProduct, firstLeg, dif_pos (Nat.succ_pos r'), Fin.zero_eta]
  rw [← (Fin.consEquiv (fun _ => Fin k)).sum_comp, Fintype.sum_prod_type]
  have hcond : ∀ (b : Fin k) (t : Fin r' → Fin k),
      (∀ m : Fin (r' + 1), m.val ≠ 0 → y m = (Fin.consEquiv (fun _ => Fin k) (b, t)) m) ↔
        t = Fin.tail y := by
    intro b t
    simp only [Fin.consEquiv_apply]
    constructor
    · intro h
      funext m'
      have := h m'.succ (by simp)
      rw [Fin.cons_succ] at this
      exact this.symm
    · intro h m hm
      rw [h]
      induction m using Fin.cases with
      | zero => exact absurd rfl hm
      | succ m' => rw [Fin.cons_succ]; rfl
  have hinner : ∀ b : Fin k, ∑ t : Fin r' → Fin k,
      X (y 0) ((Fin.consEquiv (fun _ => Fin k) (b, t)) 0) *
        (if ∀ m : Fin (r' + 1), m.val ≠ 0 → y m = (Fin.consEquiv (fun _ => Fin k) (b, t)) m
          then 1 else 0) * tens v j (Fin.consEquiv (fun _ => Fin k) (b, t)) =
      X (y 0) b * (v (j 0) b * ∏ m' : Fin r', v (j m'.succ) (y m'.succ)) := by
    intro b
    rw [Finset.sum_eq_single (Fin.tail y)]
    · rw [if_pos ((hcond b _).mpr rfl), mul_one]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, tens, Fin.prod_univ_succ, Fin.cons_succ]
      rfl
    · intro t _ ht
      rw [if_neg (fun h => ht ((hcond b t).mp h)), mul_zero, zero_mul]
    · simp
  rw [Finset.sum_congr rfl (fun b _ => hinner b)]
  have hX0 := congrFun (hXv (j 0)) (y 0)
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hX0
  have : ∑ b : Fin k, X (y 0) b * (v (j 0) b * ∏ m' : Fin r', v (j m'.succ) (y m'.succ)) =
      (∑ b : Fin k, X (y 0) b * v (j 0) b) * ∏ m' : Fin r', v (j m'.succ) (y m'.succ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  rw [this, hX0]
  simp only [Pi.smul_apply, smul_eq_mul, tens, Fin.prod_univ_succ]
  ring

lemma sum_perm_eval {r' : ℕ} (f : Fin (r' + 1) → ℂ) :
    ((r' + 1 : ℕ) : ℂ) * ∑ ρ : Equiv.Perm (Fin (r' + 1)), f (ρ 0) =
      ((r' + 1).factorial : ℂ) * ∑ a, f a := by
  have h1 : ∀ a, ∑ ρ : Equiv.Perm (Fin (r' + 1)), f (ρ a) =
      ∑ ρ : Equiv.Perm (Fin (r' + 1)), f (ρ 0) := by
    intro a
    have := Equiv.sum_comp (Equiv.mulRight (Equiv.swap (0 : Fin (r' + 1)) a)) (fun ρ => f (ρ 0))
    rw [← this]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    simp [Equiv.Perm.mul_apply]
  have h2 : ∑ a : Fin (r' + 1), ∑ ρ : Equiv.Perm (Fin (r' + 1)), f (ρ a) =
      ((r' + 1 : ℕ) : ℂ) * ∑ ρ : Equiv.Perm (Fin (r' + 1)), f (ρ 0) := by
    rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have h3 : ∑ a : Fin (r' + 1), ∑ ρ : Equiv.Perm (Fin (r' + 1)), f (ρ a) =
      ((r' + 1).factorial : ℂ) * ∑ a, f a := by
    rw [Finset.sum_comm]
    have : ∀ ρ : Equiv.Perm (Fin (r' + 1)), ∑ a, f (ρ a) = ∑ a, f a :=
      fun ρ => Equiv.sum_comp ρ f
    rw [Finset.sum_congr rfl (fun ρ _ => this ρ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← h2, h3]

lemma image_emb (I : Finset (Fin k)) (hI : I.card = r) :
    Finset.univ.image (I.orderEmbOfFin hI) = I := by
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]

lemma sum_emb (I : Finset (Fin k)) (hI : I.card = r) (g : Fin k → ℂ) :
    ∑ a, g (I.orderEmbOfFin hI a) = ∑ i ∈ I, g i := by
  conv_rhs => rw [← image_emb I hI]
  rw [Finset.sum_image (fun a _ b _ h => (I.orderEmbOfFin hI).injective h)]

section main

variable {r' : ℕ} (v : Fin k → Fin k → ℂ) (lam : Fin k → ℝ) (X : Matrix (Fin k) (Fin k) ℂ)
  (hXv : ∀ a, X *ᵥ v a = (lam a : ℂ) • v a)
include hXv

lemma firstLeg_slater (I : Finset (Fin k)) (hI : I.card = r' + 1) :
    firstLeg (r' + 1) X *ᵥ slater v I hI = ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹ •
      ∑ ρ : Equiv.Perm (Fin (r' + 1)),
        (sg ρ * (lam (I.orderEmbOfFin hI (ρ 0)) : ℂ)) • tens v ((I.orderEmbOfFin hI) ∘ ρ) := by
  rw [slater_eq, mulVec_smul, mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl (fun ρ _ => ?_)
  rw [mulVec_smul, firstLeg_tens v lam X hXv, smul_smul]
  rfl

lemma proj_firstLeg_slater (I : Finset (Fin k)) (hI : I.card = r' + 1) :
    antisymProj k (r' + 1) *ᵥ (firstLeg (r' + 1) X *ᵥ slater v I hI) =
      (((r' + 1).factorial : ℂ)⁻¹ * ∑ ρ : Equiv.Perm (Fin (r' + 1)),
        (lam (I.orderEmbOfFin hI (ρ 0)) : ℂ)) • slater v I hI := by
  rw [firstLeg_slater v lam X hXv, mulVec_smul, mulVec_sum]
  simp_rw [mulVec_smul, proj_tens_emb, smul_smul]
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  have : ∀ ρ : Equiv.Perm (Fin (r' + 1)),
      sg ρ * (lam (I.orderEmbOfFin hI (ρ 0)) : ℂ) *
        (sg ρ * ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹) =
      (lam (I.orderEmbOfFin hI (ρ 0)) : ℂ) * ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹ := by
    intro ρ
    have := sg_mul_self ρ
    linear_combination ((lam (I.orderEmbOfFin hI (ρ 0)) : ℂ) *
      ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹) * this
  rw [Finset.sum_congr rfl (fun ρ _ => this ρ), ← Finset.sum_mul, ← mul_assoc,
    mul_comm _ (∑ ρ : Equiv.Perm (Fin (r' + 1)), (lam (I.orderEmbOfFin hI (ρ 0)) : ℂ)),
    mul_assoc, sqrt_fact_sq, mul_comm]

end main

lemma scalar_id (k r' : ℕ) (hk : r' + 1 ≤ k) (A B : ℂ)
    (hB : ((r' + 1 : ℕ) : ℂ) * B = ((r' + 1).factorial : ℂ) * A) :
    (k : ℂ) / (k.choose (r' + 1) : ℂ) * (((r' + 1).factorial : ℂ)⁻¹ * B) =
      A / ((k - 1).choose (r' + 1 - 1) : ℂ) := by
  have hc : (k : ℂ) * ((k - 1).choose r' : ℂ) = (k.choose (r' + 1) : ℂ) * ((r' + 1 : ℕ) : ℂ) := by
    have := Nat.add_one_mul_choose_eq (k - 1) r'
    rw [Nat.sub_add_cancel (by omega)] at this
    exact_mod_cast this
  have h1 : (k.choose (r' + 1) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have h2 : ((k - 1).choose r' : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h3 : ((r' + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h4 : ((r' + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero r')
  simp only [Nat.add_sub_cancel]
  rw [div_mul_eq_mul_div, div_eq_div_iff h1 h2]
  have hB' : B = ((r' + 1).factorial : ℂ) * A / ((r' + 1 : ℕ) : ℂ) := by
    field_simp; linear_combination hB
  rw [hB']
  field_simp
  linear_combination A * hc

section main2

variable {r' : ℕ} (v : Fin k → Fin k → ℂ) (lam : Fin k → ℝ) (X : Matrix (Fin k) (Fin k) ℂ)
  (hXv : ∀ a, X *ᵥ v a = (lam a : ℂ) • v a)
include hXv

/-- The eigenvalue `μ_I = N⁻¹ Σ_{i∈I} λ_i`. -/
noncomputable def muC (lam : Fin k → ℝ) (r : ℕ) (I : Finset (Fin k)) : ℂ :=
  (((∑ i ∈ I, lam i) / ((k - 1).choose (r - 1) : ℝ) : ℝ) : ℂ)

omit hXv in
lemma chan_mulVec (w : (Fin (r' + 1) → Fin k) → ℂ) :
    antisymChannel k (r' + 1) X *ᵥ w = ((k : ℂ) / (k.choose (r' + 1) : ℂ)) •
      (antisymProj k (r' + 1) *ᵥ (firstLeg (r' + 1) X *ᵥ (antisymProj k (r' + 1) *ᵥ w))) := by
  unfold antisymChannel
  rw [smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

lemma E_tens_emb (hk : r' + 1 ≤ k) (I : Finset (Fin k)) (hI : I.card = r' + 1)
    (σ : Equiv.Perm (Fin (r' + 1))) :
    antisymChannel k (r' + 1) X *ᵥ tens v ((I.orderEmbOfFin hI) ∘ σ) =
      (sg σ * ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹ * muC lam (r' + 1) I) •
        slater v I hI := by
  rw [chan_mulVec X, proj_tens_emb, mulVec_smul, mulVec_smul,
    proj_firstLeg_slater v lam X hXv, smul_smul, smul_smul]
  congr 1
  have hB : ((r' + 1 : ℕ) : ℂ) * ∑ ρ : Equiv.Perm (Fin (r' + 1)),
      (lam (I.orderEmbOfFin hI (ρ 0)) : ℂ) =
      ((r' + 1).factorial : ℂ) * ∑ i ∈ I, (lam i : ℂ) := by
    rw [sum_perm_eval (fun a => (lam (I.orderEmbOfFin hI a) : ℂ)),
      sum_emb I hI (fun i => (lam i : ℂ))]
  have := scalar_id k r' hk _ _ hB
  unfold muC
  push_cast
  rw [mul_comm ((k : ℂ) / _) _, mul_assoc, this]
  simp only [Nat.add_sub_cancel]

lemma E_tens_noninj (j : Fin (r' + 1) → Fin k) (hj : ¬ Function.Injective j) :
    antisymChannel k (r' + 1) X *ᵥ tens v j = 0 := by
  rw [chan_mulVec X, proj_tens, alt_eq_zero v j hj, smul_zero, mulVec_zero,
    mulVec_zero, smul_zero]

lemma E_slater (hk : r' + 1 ≤ k) (I : Finset (Fin k)) (hI : I.card = r' + 1) :
    antisymChannel k (r' + 1) X *ᵥ slater v I hI = muC lam (r' + 1) I • slater v I hI := by
  conv_lhs => rw [slater_eq]
  rw [mulVec_smul, mulVec_sum]
  simp_rw [mulVec_smul, E_tens_emb v lam X hXv hk, smul_smul]
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  have : ∀ ρ : Equiv.Perm (Fin (r' + 1)),
      sg ρ * (sg ρ * ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹ * muC lam (r' + 1) I) =
      ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹ * muC lam (r' + 1) I := by
    intro ρ
    have := sg_mul_self ρ
    linear_combination (((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹ * muC lam (r' + 1) I) * this
  rw [Finset.sum_congr rfl (fun ρ _ => this ρ), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h := sqrt_fact_sq (r' + 1)
  have h3 : (((r' + 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h4 : (((r' + 1).factorial : ℕ) : ℂ) * (((r' + 1).factorial : ℕ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ h3
  linear_combination ((((r' + 1).factorial : ℕ) : ℂ) * muC lam (r' + 1) I) * h +
    muC lam (r' + 1) I * h4

end main2

lemma mat_ext_tens (v : Fin k → Fin k → ℂ)
    (hv : ∀ i j, ∑ l, star (v i l) * v j l = if i = j then 1 else 0)
    (A B : Matrix (Fin r → Fin k) (Fin r → Fin k) ℂ)
    (h : ∀ j, A *ᵥ tens v j = B *ᵥ tens v j) : A = B := by
  let V : Matrix (Fin r → Fin k) (Fin r → Fin k) ℂ := fun y j => tens v j y
  have hVV : Vᴴ * V = 1 := by
    ext j j'
    have := tens_inner v hv j j'
    simp only [dotProduct, Pi.star_apply] at this
    simp only [mul_apply, conjTranspose_apply, V, one_apply]
    exact this
  have hVV' : V * Vᴴ = 1 := mul_eq_one_comm.mp hVV
  have hAV : A * V = B * V := by
    ext y j
    have := congrFun (h j) y
    simp only [mulVec, dotProduct] at this
    rw [mul_apply, mul_apply]
    exact this
  calc A = A * (V * Vᴴ) := by rw [hVV', Matrix.mul_one]
    _ = (A * V) * Vᴴ := by rw [Matrix.mul_assoc]
    _ = (B * V) * Vᴴ := by rw [hAV]
    _ = B := by rw [Matrix.mul_assoc, hVV', Matrix.mul_one]

end PV2

open PV2

theorem solution (k r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) (X : Matrix (Fin k) (Fin k) ℂ)
    (lam : Fin k → ℝ) (v : Fin k → Fin k → ℂ)
    (hv : ∀ i j, ∑ l, star (v i l) * v j l = if i = j then 1 else 0)
    (hX : X = ∑ i, ((lam i : ℝ) : ℂ) • Matrix.vecMulVec (v i) (star (v i))) :
    (∀ (I : Finset (Fin k)) (hI : I.card = r),
      antisymChannel k r X *ᵥ slater v I hI =
        (((∑ i ∈ I, lam i) / ((k - 1).choose (r - 1) : ℝ) : ℝ) : ℂ) • slater v I hI) ∧
    spec (antisymChannel k r X) =
      (Finset.univ.powersetCard r).val.map
          (fun I : Finset (Fin k) => (∑ i ∈ I, lam i) / ((k - 1).choose (r - 1) : ℝ)) +
        Multiset.replicate (k ^ r - k.choose r) 0 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hdot : ∀ i a, star (v i) ⬝ᵥ v a = if i = a then 1 else 0 := by
    intro i a
    rw [← hv i a]
    simp [dotProduct]
  have hXv : ∀ a, X *ᵥ v a = (lam a : ℂ) • v a := by
    intro a
    rw [hX, Matrix.sum_mulVec, Finset.sum_eq_single a]
    · rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hdot, if_pos rfl, MulOpposite.op_one,
        one_smul]
    · intro i _ hi
      rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hdot, if_neg hi, MulOpposite.op_zero,
        zero_smul, smul_zero]
    · simp
  refine ⟨fun I hI => E_slater v lam X hXv hrk I hI, ?_⟩
  -- the matrix of Slater vectors
  set ι := {I : Finset (Fin k) // I ∈ (Finset.univ : Finset (Fin k)).powersetCard (r' + 1)}
    with hιdef
  have hcard : ∀ I : ι, I.1.card = r' + 1 := fun I => (Finset.mem_powersetCard.mp I.2).2
  let Sm : Matrix (Fin (r' + 1) → Fin k) ι ℂ := fun y I => slater v I.1 (hcard I) y
  let Dm : Matrix ι ι ℂ := Matrix.diagonal (fun I => muC lam (r' + 1) I.1)
  have hS_tens_emb : ∀ (I0 : Finset (Fin k)) (hI0 : I0.card = r' + 1) (σ : Equiv.Perm (Fin (r' + 1)))
      (I : ι), (Smᴴ *ᵥ tens v ((I0.orderEmbOfFin hI0) ∘ σ)) I =
        if I.1 = I0 then sg σ * ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹ else 0 := by
    intro I0 hI0 σ I
    have := inner_slater_tens_emb v hv I0 I.1 hI0 (hcard I) σ
    simp only [dotProduct, Pi.star_apply] at this
    simp only [mulVec, dotProduct, conjTranspose_apply, Sm]
    exact this
  have hSS : Smᴴ * Sm = 1 := by
    ext J I
    have key : star (slater v J.1 (hcard J)) ⬝ᵥ slater v I.1 (hcard I) =
        if J = I then 1 else 0 := by
      rw [slater_eq v I.1 (hcard I), dotProduct_smul, dotProduct_sum]
      simp_rw [dotProduct_smul, inner_slater_tens_emb v hv I.1 J.1 (hcard I) (hcard J)]
      by_cases hJI : J = I
      · have h1 : J.1 = I.1 := by rw [hJI]
        simp only [h1, if_true, hJI, smul_eq_mul]
        have : ∀ ρ : Equiv.Perm (Fin (r' + 1)),
            sg ρ * (sg ρ * ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹) =
            ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹ := by
          intro ρ
          have := sg_mul_self ρ
          linear_combination (((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹) * this
        rw [Finset.sum_congr rfl (fun ρ _ => this ρ), Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        have h := sqrt_fact_sq (r' + 1)
        have h3 : (((r' + 1).factorial : ℕ) : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.factorial_pos _).ne'
        have h4 : (((r' + 1).factorial : ℕ) : ℂ) * (((r' + 1).factorial : ℕ) : ℂ)⁻¹ = 1 :=
          mul_inv_cancel₀ h3
        linear_combination (((r' + 1).factorial : ℕ) : ℂ) * h + h4
      · have h1 : ¬ J.1 = I.1 := fun h => hJI (Subtype.ext h)
        simp [h1, hJI]
    simp only [dotProduct, Pi.star_apply] at key
    simp only [mul_apply, conjTranspose_apply, Sm, one_apply]
    exact key
  have hE : antisymChannel k (r' + 1) X = Sm * (Dm * Smᴴ) := by
    apply mat_ext_tens v hv
    intro j
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    by_cases hj : Function.Injective j
    · obtain ⟨I0, hI0, σ, rfl⟩ := inj_decomp j hj
      rw [E_tens_emb v lam X hXv hrk I0 hI0 σ]
      have hmem : I0 ∈ (Finset.univ : Finset (Fin k)).powersetCard (r' + 1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI0⟩
      have h1 : Smᴴ *ᵥ tens v ((I0.orderEmbOfFin hI0) ∘ σ) =
          fun I => if I = ⟨I0, hmem⟩ then sg σ * ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹
            else 0 := by
        funext I
        rw [hS_tens_emb I0 hI0 σ I]
        have : (I.1 = I0) ↔ (I = ⟨I0, hmem⟩) := by
          constructor
          · intro h; exact Subtype.ext h
          · intro h; rw [h]
        simp only [this]
      have h2 : Dm *ᵥ (fun I => if I = ⟨I0, hmem⟩ then
            sg σ * ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹ else (0 : ℂ)) =
          fun I => muC lam (r' + 1) I.1 * (if I = ⟨I0, hmem⟩ then
            sg σ * ((Real.sqrt ((r' + 1).factorial : ℝ) : ℂ))⁻¹ else 0) := by
        funext I
        exact mulVec_diagonal _ _ I
      rw [h1, h2]
      funext y
      simp only [mulVec, dotProduct, Sm, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨I0, hmem⟩]
      · simp only [if_true]
        ring
      · intro I _ hI
        rw [if_neg hI, mul_zero, mul_zero]
      · simp
    · rw [E_tens_noninj v lam X hXv j hj]
      have h1 : Smᴴ *ᵥ tens v j = 0 := by
        funext I
        have := inner_slater_tens_noninj v hv I.1 (hcard I) j hj
        simp only [dotProduct, Pi.star_apply] at this
        simp only [mulVec, dotProduct, conjTranspose_apply, Sm, Pi.zero_apply]
        exact this
      rw [h1, mulVec_zero, mulVec_zero]
  have hcardι : Fintype.card ι = k.choose (r' + 1) := by
    have h0 : Fintype.card ι = ((Finset.univ : Finset (Fin k)).powersetCard (r' + 1)).card :=
      Fintype.card_coe _
    rw [h0, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcardm : Fintype.card (Fin (r' + 1) → Fin k) = k ^ (r' + 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hle : Fintype.card ι ≤ Fintype.card (Fin (r' + 1) → Fin k) := by
    rw [hcardι, hcardm]
    exact Nat.choose_le_pow k (r' + 1)
  have hcp : (antisymChannel k (r' + 1) X).charpoly =
      ((Multiset.replicate (k ^ (r' + 1) - k.choose (r' + 1)) (0 : ℂ) +
        Finset.univ.val.map (fun I : ι => muC lam (r' + 1) I.1)).map
          (fun a => Polynomial.X - Polynomial.C a)).prod := by
    rw [hE, charpoly_mul_comm_of_le Sm (Dm * Smᴴ) hle, Matrix.mul_assoc, hSS, Matrix.mul_one,
      charpoly_diagonal, hcardι, hcardm, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, Polynomial.C_0, sub_zero,
      Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  unfold spec
  rw [hcp, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_add, Multiset.map_replicate,
    Complex.zero_re, Multiset.map_map, add_comm]
  congr 1
  rw [Finset.univ_eq_attach, Finset.attach_val]
  have : ((fun I : Finset (Fin k) => (∑ i ∈ I, lam i) / ((k - 1).choose (r' + 1 - 1) : ℝ)) ∘
      (fun I : {x // x ∈ (Finset.univ : Finset (Fin k)).powersetCard (r' + 1)} => I.1)) =
      Complex.re ∘ fun I : ι => muC lam (r' + 1) I.1 := by
    funext I
    simp [muC]
  rw [← this, ← Multiset.map_map]
  congr 1
  exact Multiset.attach_map_val _
