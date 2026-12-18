-- Prove2me | solution 1 for WernerNondistill.theorem_8_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:18:21.863134+00:00
-- url     : https://prove2.me/submissions/c177c4fe-56d4-4308-818f-ef71cb47e568

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Theorems.hex_dc.hex_93.Thm_WernerNondistill_proposition_8_2
import Theorems.hex_7b.hex_4e.Thm_WernerNondistill_theorem_6_1

open Matrix
open scoped ComplexOrder

open WernerNondistill WernerTwoCopy

namespace T83aux

section general

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

/-- Take the copies in `J` from `a` and the others from `b`. -/
def mix (J : Finset κ) (a b : ∀ i, ι i) : ∀ i, ι i := fun i => if i ∈ J then a i else b i

lemma merge_mix (J : Finset κ) (z z' : ∀ i : {i // i ∈ J}, ι i) (x y : ∀ i : {i // i ∉ J}, ι i) :
    mix J (merge J z x) (merge J z' y) = merge J z y := by
  funext i
  by_cases h : i ∈ J <;> simp [mix, merge, h]

lemma merge_symm (J : Finset κ) (z : ∀ i : {i // i ∈ J}, ι i) (x : ∀ i : {i // i ∉ J}, ι i) :
    merge J z x = (Equiv.piEquivPiSubtypeProd (· ∈ J) ι).symm (z, x) := rfl

/-- The squared Hilbert–Schmidt norm of a partial trace as a sum over pairs of configurations. -/
lemma frobSq_ptrace (J : Finset κ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    ((frobSq (ptraceJ J C) : ℝ) : ℂ) =
      ∑ a, ∑ b, C a (mix J a b) * star (C (mix J b a) b) := by
  have hn : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    intro w
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set e := Equiv.piEquivPiSubtypeProd (· ∈ J) ι with he
  set G : (∀ i : {i // i ∉ J}, ι i) → (∀ i : {i // i ∉ J}, ι i) → (∀ i : {i // i ∈ J}, ι i) →
      (∀ i : {i // i ∈ J}, ι i) → ℂ :=
    fun x y z z' => C (merge J z x) (merge J z y) * star (C (merge J z' x) (merge J z' y)) with hG
  have hL : ((frobSq (ptraceJ J C) : ℝ) : ℂ) = ∑ x, ∑ y, ∑ z, ∑ z', G x y z z' := by
    unfold frobSq ptraceJ
    simp only [Complex.ofReal_sum, hn, Matrix.of_apply, star_sum, Finset.sum_mul, Finset.mul_sum,
      hG]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have hR : ∑ a, ∑ b, C a (mix J a b) * star (C (mix J b a) b) =
      ∑ z, ∑ x, ∑ z', ∑ y, G x y z z' := by
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← merge_symm, ← merge_symm, merge_mix, merge_mix]
  rw [hL, hR]
  calc ∑ x, ∑ y, ∑ z, ∑ z', G x y z z' = ∑ x, ∑ z, ∑ y, ∑ z', G x y z z' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ z', ∑ y, G x y z z' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ z', ∑ y, G x y z z' := Finset.sum_comm

end general

section swap

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

/-- Swap the copies in `J` between the two configurations of a pair. -/
def sw (J : Finset κ) (p : (∀ i, ι i) × (∀ i, ι i)) : (∀ i, ι i) × (∀ i, ι i) :=
  (mix J p.2 p.1, mix J p.1 p.2)

lemma sw_sw (J : Finset κ) (p : (∀ i, ι i) × (∀ i, ι i)) : sw J (sw J p) = p := by
  obtain ⟨a, b⟩ := p
  simp only [sw, Prod.mk.injEq]
  constructor <;> funext i <;> by_cases h : i ∈ J <;> simp [mix, h]

lemma sw_comp (J J' : Finset κ) (p : (∀ i, ι i) × (∀ i, ι i)) :
    sw J' (sw J p) = sw (symmDiff J J') p := by
  obtain ⟨a, b⟩ := p
  simp only [sw, Prod.mk.injEq]
  constructor <;> funext i <;> by_cases h : i ∈ J <;> by_cases h' : i ∈ J' <;>
    simp [mix, h, h', Finset.mem_symmDiff]

lemma sum_sw (J : Finset κ) (f : (∀ i, ι i) × (∀ i, ι i) → ℂ) :
    ∑ p, f (sw J p) = ∑ p, f p :=
  Fintype.sum_equiv (Function.Involutive.toPerm (sw J) (sw_sw J)) _ _ (fun _ => rfl)

/-- `S(J) = ⟨Φ, Φ ∘ s_J⟩`. -/
noncomputable def S (Φ : (∀ i, ι i) × (∀ i, ι i) → ℂ) (J : Finset κ) : ℂ :=
  ∑ p, Φ p * star (Φ (sw J p))

/-- Characters of the swap group. -/
def eps (T J : Finset κ) : ℂ := ∏ i ∈ T, (if i ∈ J then -1 else 1)

lemma eps_mul (T J J' : Finset κ) : eps T J * eps T J' = eps T (symmDiff J J') := by
  unfold eps
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J <;> by_cases h' : i ∈ J' <;> simp [h, h', Finset.mem_symmDiff]

/-- `Ψ_T = Σ_J ε_T(J) Φ ∘ s_J` (unnormalized projection onto a joint eigenspace). -/
noncomputable def Psi (Φ : (∀ i, ι i) × (∀ i, ι i) → ℂ) (T : Finset κ)
    (p : (∀ i, ι i) × (∀ i, ι i)) : ℂ :=
  ∑ J : Finset κ, eps T J * Φ (sw J p)

lemma star_eps (T J : Finset κ) : star (eps T J) = eps T J := by
  unfold eps
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma norm_Psi (Φ : (∀ i, ι i) × (∀ i, ι i) → ℂ) (T : Finset κ) :
    ∑ p, Psi Φ T p * star (Psi Φ T p) =
      (2 : ℂ) ^ Fintype.card κ * ∑ K : Finset κ, eps T K * S Φ K := by
  have h1 : ∀ J J' : Finset κ, ∑ p, Φ (sw J p) * star (Φ (sw J' p)) = S Φ (symmDiff J J') := by
    intro J J'
    have h := sum_sw J (fun q => Φ q * star (Φ (sw J' (sw J q))))
    simp only [sw_sw] at h
    rw [h]
    unfold S
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sw_comp]
  calc ∑ p, Psi Φ T p * star (Psi Φ T p)
      = ∑ J : Finset κ, ∑ J' : Finset κ, eps T J * eps T J' *
          ∑ p, Φ (sw J p) * star (Φ (sw J' p)) := by
        simp only [Psi, star_sum, star_mul', star_eps, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
    _ = ∑ J : Finset κ, ∑ J' : Finset κ, eps T (symmDiff J J') * S Φ (symmDiff J J') := by
        simp only [h1, eps_mul]
    _ = ∑ _J : Finset κ, ∑ K : Finset κ, eps T K * S Φ K := by
        refine Finset.sum_congr rfl fun J _ => ?_
        exact Fintype.sum_equiv
          { toFun := fun J' => symmDiff J J', invFun := fun K => symmDiff J K,
            left_inv := fun J' => symmDiff_symmDiff_cancel_left J J',
            right_inv := fun K => symmDiff_symmDiff_cancel_left J K } _ _ (fun _ => rfl)
    _ = (2 : ℂ) ^ Fintype.card κ * ∑ K : Finset κ, eps T K * S Φ K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
        push_cast; ring

/-- Weights `w_T = (1-α)^{|T|} (1+α)^{n-|T|}`. -/
noncomputable def wt (α : ℝ) (T : Finset κ) : ℝ := (∏ _i ∈ T, (1 - α)) * ∏ _i ∈ Finset.univ \ T, (1 + α)

lemma wt_nonneg (α : ℝ) (h1 : -1 ≤ α) (h2 : α ≤ 1) (T : Finset κ) : 0 ≤ wt α T := by
  unfold wt
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => by linarith)
    (Finset.prod_nonneg fun _ _ => by linarith)

lemma weights (α : ℝ) (K : Finset κ) :
    ∑ T : Finset κ, ((wt α T : ℝ) : ℂ) * eps T K = (2 : ℂ) ^ Fintype.card κ * (α : ℂ) ^ K.card := by
  have h : ∀ T : Finset κ, ((wt α T : ℝ) : ℂ) * eps T K =
      (∏ i ∈ T, ((1 - α : ℝ) : ℂ) * (if i ∈ K then -1 else 1)) *
        ∏ i ∈ Finset.univ \ T, ((1 + α : ℝ) : ℂ) := by
    intro T
    unfold wt eps
    push_cast
    rw [Finset.prod_mul_distrib]
    ring
  simp only [h]
  rw [← Finset.powerset_univ, ← Finset.prod_add]
  have h2 : ∀ i, ((1 - α : ℝ) : ℂ) * (if i ∈ K then -1 else 1) + ((1 + α : ℝ) : ℂ) =
      2 * (if i ∈ K then (α : ℂ) else 1) := by
    intro i
    split_ifs <;> push_cast <;> ring
  simp only [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma main_identity (α : ℝ) (Φ : (∀ i, ι i) × (∀ i, ι i) → ℂ) :
    (4 : ℂ) ^ Fintype.card κ * ∑ K : Finset κ, (α : ℂ) ^ K.card * S Φ K =
      ∑ T : Finset κ, ((wt α T : ℝ) : ℂ) * ∑ p, Psi Φ T p * star (Psi Φ T p) := by
  simp only [norm_Psi, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hw := weights α K
  calc (4 : ℂ) ^ Fintype.card κ * ((α : ℂ) ^ K.card * S Φ K)
      = (2 : ℂ) ^ Fintype.card κ * (((2 : ℂ) ^ Fintype.card κ * (α : ℂ) ^ K.card) * S Φ K) := by
        rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]; ring
    _ = (2 : ℂ) ^ Fintype.card κ * ((∑ T : Finset κ, ((wt α T : ℝ) : ℂ) * eps T K) * S Φ K) := by
        rw [hw]
    _ = ∑ T : Finset κ, ((wt α T : ℝ) : ℂ) * ((2 : ℂ) ^ Fintype.card κ * (eps T K * S Φ K)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        ring

lemma rank_one_form (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hC : C.rank ≤ 1) :
    ∃ u w : (∀ i, ι i) → ℂ, ∀ x y, C x y = u x * w y := by
  unfold Matrix.rank at hC
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hC
  choose c hc using fun y : (∀ i, ι i) =>
    hv ⟨C.mulVecLin (Pi.single y 1), LinearMap.mem_range_self _ _⟩
  refine ⟨fun x => (v : (∀ i, ι i) → ℂ) x, c, fun x y => ?_⟩
  have h := congrArg (fun w : LinearMap.range C.mulVecLin => (w : (∀ i, ι i) → ℂ) x) (hc y)
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply] at h
  rw [mul_comm, h]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma qForm_eq (α : ℝ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (u w : (∀ i, ι i) → ℂ)
    (hC : ∀ x y, C x y = u x * w y) :
    ((qForm α C : ℝ) : ℂ) = ∑ K : Finset κ, (α : ℂ) ^ K.card *
      S (fun p => u p.1 * star (w p.2)) K := by
  unfold qForm
  push_cast
  simp only [frobSq_ptrace]
  refine Finset.sum_congr rfl fun K _ => ?_
  congr 1
  unfold S
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [hC, sw, star_mul', star_star]
  ring

end swap


section rank1

variable {κ : Type} [Fintype κ] [DecidableEq κ] {ι : κ → Type} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

/-- Lemma 8.1 for an arbitrary finite copy index. -/
lemma rank1_nonneg (α : ℝ) (hα1 : -1 ≤ α) (hα2 : α ≤ 1)
    (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hC : C.rank ≤ 1) : 0 ≤ qForm α C := by
  obtain ⟨u, w, huw⟩ := rank_one_form C hC
  set Φ : (∀ i, ι i) × (∀ i, ι i) → ℂ := fun p => u p.1 * star (w p.2) with hΦ
  have hq := qForm_eq α C u w huw
  have hm := main_identity (κ := κ) α Φ
  rw [← hq] at hm
  have hn : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hn] at hm
  have hreal : (4 : ℝ) ^ Fintype.card κ * qForm α C =
      ∑ T : Finset κ, wt α T * ∑ p, ‖Psi Φ T p‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast at hm ⊢
    rw [hm]
  have hnn : 0 ≤ ∑ T : Finset κ, wt α T * ∑ p, ‖Psi Φ T p‖ ^ 2 :=
    Finset.sum_nonneg fun T _ => mul_nonneg (wt_nonneg α hα1 hα2 T)
      (Finset.sum_nonneg fun p _ => sq_nonneg _)
  rw [← hreal] at hnn
  have h4 : (0 : ℝ) < 4 ^ Fintype.card κ := by positivity
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_pos_of_neg h4 hneg
  linarith

end rank1

section decomp

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A rank-at-most-two operator on a space of dimension at least two is `∑_r |e_r⟩⟨d_r|` with
`e_1, e_2` orthonormal. -/
lemma decomp2 (C : Matrix X X ℂ) (hC : C.rank ≤ 2) (hX : 2 ≤ Fintype.card X) :
    ∃ e d : Fin 2 → X → ℂ, (∀ r s, ∑ x, star (e r x) * e s x = if r = s then 1 else 0) ∧
      C = Matrix.of fun x y => ∑ r, e r x * star (d r y) := by
  have hA : (C * Cᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self C
  set b := hA.eigenvectorBasis with hb
  set μ := hA.eigenvalues with hμ
  set u : X → X → ℂ := fun i => ⇑(b i) with hu
  set T := Finset.univ.filter (fun i => μ i ≠ 0) with hT
  have hTc : T.card ≤ 2 := by
    have : T.card = Fintype.card {i // μ i ≠ 0} := by rw [Fintype.card_subtype]
    rw [this, hμ, ← hA.rank_eq_card_non_zero_eigs, Matrix.rank_self_mul_conjTranspose]
    exact hC
  obtain ⟨F, hTF, hF2⟩ := Finset.exists_superset_card_eq hTc hX
  obtain ⟨t1, t2, hne, hFeq⟩ := Finset.card_eq_two.mp hF2
  have horth : ∀ i j, ∑ x, star (u i x) * u j x = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [← h, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]; rfl
  have hcomp : ∀ x z, ∑ i, u i x * star (u i z) = if x = z then 1 else 0 := by
    intro x z
    have hU : (hA.eigenvectorUnitary : Matrix X X ℂ) * star (hA.eigenvectorUnitary : Matrix X X ℂ) = 1 :=
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    have h := congrFun (congrFun hU x) z
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hker : ∀ i, μ i = 0 → ∀ y, ∑ z, C z y * star (u i z) = 0 := by
    intro i hi y
    have hv : Cᴴ *ᵥ u i = 0 := by
      have hn : (star (Cᴴ *ᵥ u i) ⬝ᵥ (Cᴴ *ᵥ u i)) = 0 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.mulVec_mulVec, hu]
        simp only
        rw [Matrix.IsHermitian.mulVec_eigenvectorBasis, ← hμ, hi, zero_smul, dotProduct_zero]
      exact dotProduct_star_self_eq_zero.mp (by rw [← hn]) |> fun h => by
        simpa using (dotProduct_self_star_eq_zero.mp (by rwa [dotProduct_comm] at hn))
    have := congrFun hv y
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply] at this
    have h2 := congrArg star this
    rw [star_sum, star_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_mul', star_star]
  refine ⟨![u t1, u t2], ![Cᴴ *ᵥ u t1, Cᴴ *ᵥ u t2], ?_, ?_⟩
  · intro r s
    fin_cases r <;> fin_cases s
    · show ∑ x, star (u t1 x) * u t1 x = _; rw [horth]; simp
    · show ∑ x, star (u t1 x) * u t2 x = _; rw [horth, if_neg hne]; simp
    · show ∑ x, star (u t2 x) * u t1 x = _; rw [horth, if_neg (Ne.symm hne)]; simp
    · show ∑ x, star (u t2 x) * u t2 x = _; rw [horth]; simp
  · ext x y
    have hstar : ∀ v : X → ℂ, star ((Cᴴ *ᵥ v) y) = ∑ z, C z y * star (v z) := by
      intro v
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
        star_star]
    simp only [Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hstar]
    have h1 : C x y = ∑ i, u i x * ∑ z, C z y * star (u i z) := by
      have : C x y = ∑ z, (∑ i, u i x * star (u i z)) * C z y := by
        simp only [hcomp]
        rw [Finset.sum_eq_single x (fun z _ hz => by rw [if_neg (Ne.symm hz), zero_mul])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [if_pos rfl, one_mul]
      rw [this]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ F)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ F), u i x * ∑ z, C z y * star (u i z) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiF : i ∉ F := (Finset.mem_filter.mp hi).2
      have hi' : μ i = 0 := by
        by_contra h
        exact hiF (hTF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [hker i hi' y, mul_zero]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, hFeq, Finset.sum_pair hne]

end decomp

section trace

lemma perm4 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (g : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ d, ∑ c, ∑ a, ∑ b, g a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ a, ∑ b, ∑ d, ∑ c, g a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, g a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, g a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, g a b c d :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, g a b c d := Finset.sum_congr rfl fun d _ => Finset.sum_comm


variable {X : Type} [Fintype X] [DecidableEq X]

/-- `|Tr C|² ≤ 2‖C‖²` for `rank C ≤ 2` (eq. (18)). -/
lemma trace_bound (C : Matrix X X ℂ) (hC : C.rank ≤ 2) : ‖C.trace‖ ^ 2 ≤ 2 * frobSq C := by
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨e, d, he, rfl⟩ := decomp2 C hC hX
    have hfro : frobSq (Matrix.of fun x y => ∑ r, e r x * star (d r y)) = ∑ r, ∑ y, ‖d r y‖ ^ 2 := by
      have hc : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
        intro z; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      apply Complex.ofReal_injective
      unfold frobSq
      push_cast
      simp only [← Complex.ofReal_pow, hc, Matrix.of_apply]
      have : ∀ x y, star (∑ r, e r x * star (d r y)) * (∑ r, e r x * star (d r y)) =
          ∑ r, ∑ r', (star (e r x) * e r' x) * (d r y * star (d r' y)) := by
        intro x y
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
        rw [star_mul', star_star]; ring
      simp only [this]
      have h4 : ∑ x, ∑ y, ∑ r, ∑ r', (star (e r x) * e r' x) * (d r y * star (d r' y)) =
          ∑ r, ∑ r', (∑ x, star (e r x) * e r' x) * (∑ y, d r y * star (d r' y)) := by
        rw [perm4, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_mul_sum]
      rw [h4]
      simp only [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
      rw [mul_comm]
    have htr : (Matrix.of fun x y => ∑ r, e r x * star (d r y)).trace =
        ∑ r, ∑ x, e r x * star (d r x) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [Finset.sum_comm]
    rw [hfro, htr]
    -- |∑_r ⟨d_r, e_r⟩| ≤ ∑_r ‖d_r‖
    have hcs : ∀ r, ‖∑ x, e r x * star (d r x)‖ ^ 2 ≤ ∑ x, ‖d r x‖ ^ 2 := by
      intro r
      have h1 : ‖∑ x, e r x * star (d r x)‖ ≤ ∑ x, ‖e r x‖ * ‖d r x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_star]
      have h2 : (∑ x, ‖e r x‖ * ‖d r x‖) ^ 2 ≤ (∑ x, ‖e r x‖ ^ 2) * (∑ x, ‖d r x‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have h3 : ∑ x, ‖e r x‖ ^ 2 = 1 := by
        have := he r r
        rw [if_pos rfl] at this
        have h' : ∑ x, star (e r x) * e r x = ((∑ x, ‖e r x‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
        rw [h'] at this
        exact_mod_cast this
      rw [h3, one_mul] at h2
      have h0 : 0 ≤ ∑ x, ‖e r x‖ * ‖d r x‖ := Finset.sum_nonneg fun x _ => by positivity
      nlinarith [norm_nonneg (∑ x, e r x * star (d r x))]
    have hsum : ‖∑ r, ∑ x, e r x * star (d r x)‖ ≤
        ‖∑ x, e 0 x * star (d 0 x)‖ + ‖∑ x, e 1 x * star (d 1 x)‖ := by
      rw [Fin.sum_univ_two]; exact norm_add_le _ _
    have hF : ∑ r, ∑ y, ‖d r y‖ ^ 2 = ∑ y, ‖d 0 y‖ ^ 2 + ∑ y, ‖d 1 y‖ ^ 2 := Fin.sum_univ_two _
    rw [hF]
    have h0 := hcs 0
    have h1 := hcs 1
    have hn0 := norm_nonneg (∑ x, e 0 x * star (d 0 x))
    have hn1 := norm_nonneg (∑ x, e 1 x * star (d 1 x))
    have hs0 := norm_nonneg (∑ r, ∑ x, e r x * star (d r x))
    have hsq : ‖∑ r, ∑ x, e r x * star (d r x)‖ ^ 2 ≤
        (‖∑ x, e 0 x * star (d 0 x)‖ + ‖∑ x, e 1 x * star (d 1 x)‖) ^ 2 :=
      pow_le_pow_left₀ hs0 hsum 2
    nlinarith [sq_nonneg (‖∑ x, e 0 x * star (d 0 x)‖ - ‖∑ x, e 1 x * star (d 1 x)‖)]
  · -- `X` has at most one element
    have hsub : Subsingleton X := by
      rw [← Fintype.card_le_one_iff_subsingleton]; omega
    rcases isEmpty_or_nonempty X with hE | hNE
    · have h0 : C.trace = 0 := by simp [Matrix.trace]
      have hf : 0 ≤ frobSq C := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      rw [h0, norm_zero]; nlinarith
    · obtain ⟨x0⟩ := hNE
      have ht : C.trace = C x0 x0 := by
        simp only [Matrix.trace, Matrix.diag]; rw [Fintype.sum_subsingleton _ x0]
      have hf : frobSq C = ‖C x0 x0‖ ^ 2 := by
        unfold frobSq; rw [Fintype.sum_subsingleton _ x0, Fintype.sum_subsingleton _ x0]
      rw [ht, hf]; nlinarith [sq_nonneg ‖C x0 x0‖]

end trace

section small

variable {κ : Type} [Fintype κ] [DecidableEq κ] {ι : κ → Type} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

lemma hcast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma sum_finset_one (i0 : κ) (hκ : ∀ i, i = i0) (f : Finset κ → ℝ) :
    ∑ J : Finset κ, f J = f ∅ + f {i0} := by
  have : (Finset.univ : Finset (Finset κ)) = {∅, {i0}} := by
    ext J
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsub : J ⊆ {i0} := fun i _ => by rw [hκ i]; exact Finset.mem_singleton_self _
    exact Finset.subset_singleton_iff.mp hsub
  rw [this, Finset.sum_pair (Finset.singleton_ne_empty i0).symm]

lemma qForm_one (i0 : κ) (hκ : ∀ i, i = i0) (α : ℝ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    qForm α C = frobSq C + α * ‖C.trace‖ ^ 2 := by
  unfold qForm
  rw [sum_finset_one i0 hκ]
  have h0 : frobSq (ptraceJ (∅ : Finset κ) C) = frobSq C := by
    apply Complex.ofReal_injective
    rw [frobSq_ptrace]
    unfold frobSq
    push_cast
    simp only [← Complex.ofReal_pow, hcast]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 : mix (∅ : Finset κ) a b = b := by funext i; simp [mix]
    have h2 : mix (∅ : Finset κ) b a = a := by funext i; simp [mix]
    rw [h1, h2, mul_comm]
  have h1 : frobSq (ptraceJ ({i0} : Finset κ) C) = ‖C.trace‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [frobSq_ptrace, hcast]
    have hm : ∀ a b : ∀ i, ι i, mix ({i0} : Finset κ) a b = a := by
      intro a b; funext i; simp [mix, hκ i]
    simp only [hm]
    rw [Matrix.trace, star_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.diag]; ring
  rw [h0, h1]
  simp

lemma one_nonneg (i0 : κ) (hκ : ∀ i, i = i0) (α : ℝ) (hα1 : -1 / 2 ≤ α) (hα2 : α ≤ 1)
    (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hC : C.rank ≤ 2) : 0 ≤ qForm α C := by
  rw [qForm_one i0 hκ]
  have htb := trace_bound C hC
  have hF : 0 ≤ frobSq C := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hT : 0 ≤ ‖C.trace‖ ^ 2 := sq_nonneg _
  rcases le_or_gt 0 α with h0 | h0
  · positivity
  · nlinarith [mul_le_mul_of_nonpos_left htb h0.le]

lemma sum_finset_two (i1 i2 : κ) (h12 : i1 ≠ i2) (hκ : ∀ i, i = i1 ∨ i = i2) (f : Finset κ → ℝ) :
    ∑ J : Finset κ, f J = f ∅ + f {i2} + (f {i1} + f {i1, i2}) := by
  have hu : (Finset.univ : Finset κ) = {i1, i2} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hκ i
  have hnot : i1 ∉ ({i2} : Finset κ) := by simp [h12]
  have hps : ({i2} : Finset κ).powerset = {∅, {i2}} := by
    ext t; simp [Finset.subset_singleton_iff]
  rw [← Finset.powerset_univ, hu, Finset.sum_powerset_insert hnot, hps,
    Finset.sum_pair (Finset.singleton_ne_empty i2).symm, Finset.sum_pair (Finset.singleton_ne_empty i2).symm,
    Finset.insert_empty]

/-- The relabelling `κ ≃ Fin 2` sending `i1 ↦ 0`, `i2 ↦ 1`. -/
def e2 (i1 i2 : κ) (h12 : i1 ≠ i2) (hκ : ∀ i, i = i1 ∨ i = i2) : κ ≃ Fin 2 where
  toFun i := if i = i1 then 0 else 1
  invFun j := if j = 0 then i1 else i2
  left_inv i := by
    by_cases h : i = i1
    · simp [h]
    · have : i = i2 := (hκ i).resolve_left h
      subst this
      simp [h]
  right_inv j := by
    fin_cases j
    · simp
    · simp [Ne.symm h12]

/-- Configurations of a two-copy block as pairs. -/
def EE (i1 i2 : κ) (h12 : i1 ≠ i2) (hκ : ∀ i, i = i1 ∨ i = i2) :
    (∀ i, ι i) ≃ ι ((e2 i1 i2 h12 hκ).symm 0) × ι ((e2 i1 i2 h12 hκ).symm 1) :=
  (Equiv.piCongrLeft' ι (e2 i1 i2 h12 hκ)).trans (piFinTwoEquiv fun j => ι ((e2 i1 i2 h12 hκ).symm j))

lemma e2_symm0 (i1 i2 : κ) (h12 : i1 ≠ i2) (hκ : ∀ i, i = i1 ∨ i = i2) :
    (e2 i1 i2 h12 hκ).symm 0 = i1 := by
  simp [e2]

lemma e2_symm1 (i1 i2 : κ) (h12 : i1 ≠ i2) (hκ : ∀ i, i = i1 ∨ i = i2) :
    (e2 i1 i2 h12 hκ).symm 1 = i2 := by
  simp [e2]

lemma EE_fst (i1 i2 : κ) (h12 : i1 ≠ i2) (hκ : ∀ i, i = i1 ∨ i = i2) (x : ∀ i, ι i) :
    (EE i1 i2 h12 hκ x).1 = x ((e2 i1 i2 h12 hκ).symm 0) := rfl

lemma EE_snd (i1 i2 : κ) (h12 : i1 ≠ i2) (hκ : ∀ i, i = i1 ∨ i = i2) (x : ∀ i, ι i) :
    (EE i1 i2 h12 hκ x).2 = x ((e2 i1 i2 h12 hκ).symm 1) := rfl

lemma mix1 (i1 i2 : κ) (h12 : i1 ≠ i2) (hκ : ∀ i, i = i1 ∨ i = i2)
    (p q : ι ((e2 i1 i2 h12 hκ).symm 0) × ι ((e2 i1 i2 h12 hκ).symm 1)) :
    mix ({i1} : Finset κ) ((EE i1 i2 h12 hκ).symm p) ((EE i1 i2 h12 hκ).symm q) =
      (EE i1 i2 h12 hκ).symm (p.1, q.2) := by
  apply (EE i1 i2 h12 hκ).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · rw [EE_fst]
    have hm : (e2 i1 i2 h12 hκ).symm 0 ∈ ({i1} : Finset κ) := by
      rw [e2_symm0]; exact Finset.mem_singleton_self _
    simp only [mix, if_pos hm]
    exact congrArg Prod.fst ((EE i1 i2 h12 hκ).apply_symm_apply p)
  · rw [EE_snd]
    have hm : (e2 i1 i2 h12 hκ).symm 1 ∉ ({i1} : Finset κ) := by
      rw [e2_symm1]; simp [Ne.symm h12]
    simp only [mix, if_neg hm]
    exact congrArg Prod.snd ((EE i1 i2 h12 hκ).apply_symm_apply q)

lemma mix2 (i1 i2 : κ) (h12 : i1 ≠ i2) (hκ : ∀ i, i = i1 ∨ i = i2)
    (p q : ι ((e2 i1 i2 h12 hκ).symm 0) × ι ((e2 i1 i2 h12 hκ).symm 1)) :
    mix ({i2} : Finset κ) ((EE i1 i2 h12 hκ).symm p) ((EE i1 i2 h12 hκ).symm q) =
      (EE i1 i2 h12 hκ).symm (q.1, p.2) := by
  apply (EE i1 i2 h12 hκ).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · rw [EE_fst]
    have hm : (e2 i1 i2 h12 hκ).symm 0 ∉ ({i2} : Finset κ) := by
      rw [e2_symm0]; simp [h12]
    simp only [mix, if_neg hm]
    exact congrArg Prod.fst ((EE i1 i2 h12 hκ).apply_symm_apply q)
  · rw [EE_snd]
    have hm : (e2 i1 i2 h12 hκ).symm 1 ∈ ({i2} : Finset κ) := by
      rw [e2_symm1]; exact Finset.mem_singleton_self _
    simp only [mix, if_pos hm]
    exact congrArg Prod.snd ((EE i1 i2 h12 hκ).apply_symm_apply p)

lemma qForm_two (i1 i2 : κ) (h12 : i1 ≠ i2) (hκ : ∀ i, i = i1 ∨ i = i2) (α : ℝ)
    (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    qForm α C = frobSq (C.submatrix (EE i1 i2 h12 hκ).symm (EE i1 i2 h12 hκ).symm) +
      α * (frobSq (tr1 (C.submatrix (EE i1 i2 h12 hκ).symm (EE i1 i2 h12 hκ).symm)) +
        frobSq (tr2 (C.submatrix (EE i1 i2 h12 hκ).symm (EE i1 i2 h12 hκ).symm))) +
      α ^ 2 * ‖(C.submatrix (EE i1 i2 h12 hκ).symm (EE i1 i2 h12 hκ).symm).trace‖ ^ 2 := by
  set E := EE i1 i2 h12 hκ with hE
  set C' := C.submatrix E.symm E.symm with hC'
  have reidx : ∀ g : (∀ i, ι i) → (∀ i, ι i) → ℂ,
      ∑ a, ∑ b, g a b = ∑ p, ∑ q, g (E.symm p) (E.symm q) := by
    intro g
    rw [← Fintype.sum_equiv E.symm (fun p => ∑ b, g (E.symm p) b) (fun a => ∑ b, g a b)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (Fintype.sum_equiv E.symm _ _ (fun _ => rfl)).symm
  have f0 : frobSq (ptraceJ (∅ : Finset κ) C) = frobSq C' := by
    apply Complex.ofReal_injective
    rw [frobSq_ptrace]
    have h1 : ∀ a b : ∀ i, ι i, mix (∅ : Finset κ) a b = b := by intro a b; funext i; simp [mix]
    simp only [h1]
    rw [reidx]
    unfold frobSq
    push_cast
    simp only [← Complex.ofReal_pow, hcast, hC', Matrix.submatrix_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have f1 : frobSq (ptraceJ ({i1} : Finset κ) C) = frobSq (tr1 C') := by
    apply Complex.ofReal_injective
    rw [frobSq_ptrace, reidx]
    have m1 : ∀ p q, mix ({i1} : Finset κ) (E.symm p) (E.symm q) = E.symm (p.1, q.2) :=
      mix1 i1 i2 h12 hκ
    simp only [m1]
    unfold frobSq
    push_cast
    simp only [← Complex.ofReal_pow, hcast, tr1, star_sum, Finset.sum_mul_sum, hC',
      Matrix.submatrix_apply]
    simp only [Fintype.sum_prod_type]
    -- LHS: ∑ u ∑ v ∑ u' ∑ v' ; RHS: ∑ v ∑ v' ∑ u ∑ u'
    calc ∑ u, ∑ v, ∑ u', ∑ v', C (E.symm (u, v)) (E.symm (u, v')) * star (C (E.symm (u', v)) (E.symm (u', v')))
        = ∑ v, ∑ u, ∑ u', ∑ v', C (E.symm (u, v)) (E.symm (u, v')) * star (C (E.symm (u', v)) (E.symm (u', v'))) :=
          Finset.sum_comm
      _ = ∑ v, ∑ u, ∑ v', ∑ u', C (E.symm (u, v)) (E.symm (u, v')) * star (C (E.symm (u', v)) (E.symm (u', v'))) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ v, ∑ v', ∑ u, ∑ u', C (E.symm (u, v)) (E.symm (u, v')) * star (C (E.symm (u', v)) (E.symm (u', v'))) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v, ∑ v', ∑ u', ∑ u, C (E.symm (u, v)) (E.symm (u, v')) * star (C (E.symm (u', v)) (E.symm (u', v'))) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
          ring
  have f2 : frobSq (ptraceJ ({i2} : Finset κ) C) = frobSq (tr2 C') := by
    apply Complex.ofReal_injective
    rw [frobSq_ptrace, reidx]
    have m2 : ∀ p q, mix ({i2} : Finset κ) (E.symm p) (E.symm q) = E.symm (q.1, p.2) :=
      mix2 i1 i2 h12 hκ
    simp only [m2]
    unfold frobSq
    push_cast
    simp only [← Complex.ofReal_pow, hcast, tr2, star_sum, Finset.sum_mul_sum, hC',
      Matrix.submatrix_apply]
    simp only [Fintype.sum_prod_type]
    calc ∑ u, ∑ v, ∑ u', ∑ v', C (E.symm (u, v)) (E.symm (u', v)) * star (C (E.symm (u, v')) (E.symm (u', v')))
        = ∑ u, ∑ u', ∑ v, ∑ v', C (E.symm (u, v)) (E.symm (u', v)) * star (C (E.symm (u, v')) (E.symm (u', v'))) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u, ∑ u', ∑ v', ∑ v, C (E.symm (u, v)) (E.symm (u', v)) * star (C (E.symm (u, v')) (E.symm (u', v'))) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ =>
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
          ring
  have f3 : frobSq (ptraceJ ({i1, i2} : Finset κ) C) = ‖C'.trace‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [frobSq_ptrace, hcast]
    have hm : ∀ a b : ∀ i, ι i, mix ({i1, i2} : Finset κ) a b = a := by
      intro a b; funext i
      have : i ∈ ({i1, i2} : Finset κ) := by
        rcases hκ i with h | h <;> simp [h]
      simp [mix, this]
    simp only [hm]
    have htr : C'.trace = C.trace := by
      simp only [Matrix.trace, Matrix.diag, hC', Matrix.submatrix_apply]
      exact Fintype.sum_equiv E.symm _ _ (fun _ => rfl)
    rw [htr, Matrix.trace, star_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.diag]; ring
  unfold qForm
  rw [sum_finset_two i1 i2 h12 hκ, f0, f1, f2, f3, Finset.card_empty, Finset.card_singleton,
    Finset.card_singleton, Finset.card_pair h12]
  ring

lemma two_nonneg (i1 i2 : κ) (h12 : i1 ≠ i2) (hκ : ∀ i, i = i1 ∨ i = i2) (α : ℝ)
    (hα1 : -1 / 2 ≤ α) (hα2 : α ≤ 1) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hC : C.rank ≤ 2) :
    0 ≤ qForm α C := by
  rw [qForm_two i1 i2 h12 hκ]
  set C' := C.submatrix (EE i1 i2 h12 hκ).symm (EE i1 i2 h12 hκ).symm with hC'
  have hr : C'.rank ≤ 2 := by rw [hC', Matrix.rank_submatrix]; exact hC
  have h61 := (WernerNondistill.theorem_6_1 (U := ι ((e2 i1 i2 h12 hκ).symm 0))
    (V := ι ((e2 i1 i2 h12 hκ).symm 1))).1 C' hr
  have htb := trace_bound C' hr
  set F := frobSq C'
  set S1 := frobSq (tr1 C')
  set S2 := frobSq (tr2 C')
  set T2 := ‖C'.trace‖ ^ 2
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hT2 : 0 ≤ T2 := sq_nonneg _
  have hF : 0 ≤ F := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  rcases le_or_gt 0 α with h0 | h0
  · positivity
  · have h1 : α * (2 * F + 1 / 2 * T2) ≤ α * (S1 + S2) := mul_le_mul_of_nonpos_left h61 h0.le
    have hc : α / 2 + α ^ 2 ≤ 0 := by nlinarith
    have h2 : (α / 2 + α ^ 2) * T2 ≥ (α / 2 + α ^ 2) * (2 * F) := mul_le_mul_of_nonpos_left htb hc
    have h3 : 0 ≤ (1 + α) * (1 + 2 * α) * F :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hF
    nlinarith [h1, h2, h3]

end small

end T83aux

namespace T83aux

section slice

variable {k : ℕ} {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {m : ℕ}

/-- A nonzero block tensor product bounds the rank of each factor. -/
lemma factor_rank (blk : Fin k → Fin m)
    (Cb : ∀ r : Fin m, Matrix (∀ i : {i // blk i = r}, ι i) (∀ i : {i // blk i = r}, ι i) ℂ)
    (hne : blockTensor blk Cb ≠ 0) (r : Fin m) :
    (Cb r).rank ≤ (blockTensor blk Cb).rank := by
  obtain ⟨x0, y0, hxy⟩ : ∃ x0 y0, blockTensor blk Cb x0 y0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext fun x y => h x y)
  set emb : (∀ i : {i // blk i = r}, ι i) → (∀ i, ι i) :=
    fun z i => if h : blk i = r then z ⟨i, h⟩ else x0 i with hemb
  set emb' : (∀ i : {i // blk i = r}, ι i) → (∀ i, ι i) :=
    fun w i => if h : blk i = r then w ⟨i, h⟩ else y0 i with hemb'
  set c : ℂ := ∏ s ∈ ({r} : Finset (Fin m))ᶜ,
    Cb s (fun i => x0 i) (fun i => y0 i) with hc
  have hsplit : ∀ x y : ∀ i, ι i, blockTensor blk Cb x y =
      Cb r (fun i => x i) (fun i => y i) * ∏ s ∈ ({r} : Finset (Fin m))ᶜ,
        Cb s (fun i => x i) (fun i => y i) := by
    intro x y
    simp only [blockTensor, Matrix.of_apply]
    exact Fintype.prod_eq_mul_prod_compl r _
  have hc0 : c ≠ 0 := by
    intro h0
    apply hxy
    rw [hsplit, ← hc, h0, mul_zero]
  have hres : ∀ (z : ∀ i : {i // blk i = r}, ι i) (s : Fin m), s ≠ r →
      (fun i : {i // blk i = s} => emb z i) = (fun i : {i // blk i = s} => x0 i) := by
    intro z s hs
    funext i
    have : blk i.1 ≠ r := by rw [i.2]; exact hs
    simp only [hemb, dif_neg this]
  have hres' : ∀ (w : ∀ i : {i // blk i = r}, ι i) (s : Fin m), s ≠ r →
      (fun i : {i // blk i = s} => emb' w i) = (fun i : {i // blk i = s} => y0 i) := by
    intro w s hs
    funext i
    have : blk i.1 ≠ r := by rw [i.2]; exact hs
    simp only [hemb', dif_neg this]
  have hself : ∀ z : ∀ i : {i // blk i = r}, ι i, (fun i : {i // blk i = r} => emb z i) = z := by
    intro z; funext i; simp only [hemb, dif_pos i.2]
  have hself' : ∀ w : ∀ i : {i // blk i = r}, ι i, (fun i : {i // blk i = r} => emb' w i) = w := by
    intro w; funext i; simp only [hemb', dif_pos i.2]
  have hsub : (blockTensor blk Cb).submatrix emb emb' = c • Cb r := by
    ext z w
    rw [Matrix.submatrix_apply, hsplit, Matrix.smul_apply, smul_eq_mul, hself, hself', mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun s hs => ?_
    have hs' : s ≠ r := by simpa using hs
    rw [hres z s hs', hres' w s hs']
  have h1 : (c • Cb r).rank = (Cb r).rank :=
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc0)
  rw [← h1, ← hsub]
  exact Matrix.rank_submatrix_le _ _ _

end slice

end T83aux

open WernerNondistill T83aux in
/-- **Theorem 8.3** (block-local rank-two witnesses cannot violate `q_k(−1/2, ·) ≥ 0`). -/
theorem solution (k : ℕ) {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (m : ℕ) (blk : Fin k → Fin m)
    (Cb : ∀ r : Fin m, Matrix (∀ i : {i // blk i = r}, ι i) (∀ i : {i // blk i = r}, ι i) ℂ)
    (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hfac : C = blockTensor blk Cb) (hne : C ≠ 0)
    (hrank : C.rank ≤ 2)
    (hblk : ∀ r : Fin m, (Cb r).rank = 2 → Fintype.card {i // blk i = r} ≤ 2) :
    (∀ α : ℝ, -1 / 2 ≤ α → α ≤ 1 → 0 ≤ qForm α C) ∧ ¬ (qForm (-1 / 2) C < 0) := by
  subst hfac
  have hfactor : ∀ α : ℝ, -1 / 2 ≤ α → α ≤ 1 → ∀ r : Fin m, 0 ≤ qForm α (Cb r) := by
    intro α hα1 hα2 r
    have hr2 : (Cb r).rank ≤ 2 := (factor_rank blk Cb hne r).trans hrank
    rcases Nat.lt_or_ge (Cb r).rank 2 with hlt | hge
    · exact rank1_nonneg α (by linarith) hα2 (Cb r) (by omega)
    · have heq : (Cb r).rank = 2 := le_antisymm hr2 hge
      have hcard := hblk r heq
      rcases Nat.lt_or_ge (Fintype.card {i // blk i = r}) 1 with h0 | h1
      · -- empty block: the factor is `1 × 1`
        exfalso
        have hc0 : Fintype.card {i // blk i = r} = 0 := by omega
        have : IsEmpty {i // blk i = r} := Fintype.card_eq_zero_iff.mp hc0
        have hle := Matrix.rank_le_card_width (Cb r)
        have hone : Fintype.card (∀ i : {i // blk i = r}, ι i) = 1 := by
          rw [Fintype.card_pi]; simp
        omega
      · rcases Nat.lt_or_ge (Fintype.card {i // blk i = r}) 2 with h1' | h2
        · have hc1 : Fintype.card {i // blk i = r} = 1 := by omega
          obtain ⟨i0, hi0⟩ := Fintype.card_eq_one_iff.mp hc1
          exact one_nonneg i0 hi0 α hα1 hα2 (Cb r) hr2
        · have hc2 : Fintype.card {i // blk i = r} = 2 := by omega
          have hu : (Finset.univ : Finset {i // blk i = r}).card = 2 := by
            rw [Finset.card_univ]; exact hc2
          obtain ⟨i1, i2, h12, hU⟩ := Finset.card_eq_two.mp hu
          have hκ : ∀ i : {i // blk i = r}, i = i1 ∨ i = i2 := by
            intro i
            have : i ∈ (Finset.univ : Finset {i // blk i = r}) := Finset.mem_univ _
            rw [hU] at this
            simpa using this
          exact two_nonneg i1 i2 h12 hκ α hα1 hα2 (Cb r) hr2
  have hpos : ∀ α : ℝ, -1 / 2 ≤ α → α ≤ 1 → 0 ≤ qForm α (blockTensor blk Cb) := by
    intro α hα1 hα2
    rw [WernerNondistill.proposition_8_2 k m blk Cb α]
    exact Finset.prod_nonneg fun r _ => hfactor α hα1 hα2 r
  refine ⟨hpos, ?_⟩
  exact not_lt.mpr (hpos (-1 / 2) le_rfl (by norm_num))
