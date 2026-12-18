-- Prove2me | solution 1 for ExplicitSuperadd.nonadditivity_criterion
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:00:23.727931+00:00
-- url     : https://prove2.me/submissions/0cb5aaa7-94a9-4031-9ce9-d7c7ba9269c4

import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_de.hex_96.Def_ExplicitSuperadd_TwoCopy
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders
import Definitions.hex_92.hex_07.Def_WolfAreaLaw_entropy
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Theorems.hex_79.hex_cc.Thm_ExplicitSuperadd_lemma_3
import Theorems.hex_2e.hex_3f.Thm_ExplicitSuperadd_proposition_2
import Theorems.hex_6d.hex_c1.Thm_ExplicitSuperadd_lemma_4

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open ExplicitSuperadd
open Matrix
open scoped ComplexOrder

namespace NA

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def cjS (n : Type) [Fintype n] [DecidableEq n] : Matrix n n ℂ →⋆ₐ[ℝ] Matrix n n ℂ :=
  { (Complex.conjAe.toAlgHom).mapMatrix with
    map_star' := by
      intro A
      ext i j
      simp [Matrix.star_apply, Complex.conjAe] }

lemma cjS_apply (A : Matrix ι ι ℂ) : cjS ι A = A.map (starRingEnd ℂ) := by
  ext i j
  simp [cjS, Complex.conjAe]

lemma cjS_cont : Continuous (cjS ι) := by
  have : (cjS ι : Matrix ι ι ℂ → Matrix ι ι ℂ) = fun A => A.map (starRingEnd ℂ) := by
    funext A; exact cjS_apply A
  rw [this]
  exact Continuous.matrix_map continuous_id Complex.continuous_conj

lemma cfc_real (Y : Matrix ι ι ℂ) (hY : Y.IsHermitian) (hYr : Y.map (starRingEnd ℂ) = Y)
    (f : ℝ → ℝ) : (hY.cfc f).map (starRingEnd ℂ) = hY.cfc f := by
  rw [← hY.cfc_eq f, ← cjS_apply]
  have hsa : IsSelfAdjoint Y := hY
  have hsa' : IsSelfAdjoint (cjS ι Y) := by rw [cjS_apply, hYr]; exact hsa
  rw [StarAlgHomClass.map_cfc (cjS ι) f Y ((Matrix.finite_real_spectrum).continuousOn f)
    cjS_cont hsa hsa', cjS_apply, hYr]

lemma map_mul_c {m : Type} [Fintype m] (A B : Matrix m m ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) :=
  Matrix.map_mul

lemma map_ct_c {m : Type} (A : Matrix m m ℂ) :
    (Aᴴ).map (starRingEnd ℂ) = (A.map (starRingEnd ℂ))ᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply]

lemma map_map_c {m : Type} (A : Matrix m m ℂ) :
    (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by
  ext i j; simp

lemma trace_map_c {m : Type} [Fintype m] (A : Matrix m m ℂ) :
    (A.map (starRingEnd ℂ)).trace = starRingEnd ℂ A.trace := by
  simp [Matrix.trace, map_sum]

lemma map_one_c {m : Type} [DecidableEq m] : (1 : Matrix m m ℂ).map (starRingEnd ℂ) = 1 := by
  ext i j; simp [Matrix.one_apply]

lemma map_sub_c {m : Type} (A B : Matrix m m ℂ) :
    (A - B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) - B.map (starRingEnd ℂ) := by
  ext i j; simp

lemma chanConj_eq {κ : Type} [Fintype κ] [DecidableEq κ] (U : κ → Matrix ι ι ℂ) (H : Matrix ι ι ℂ)
    (hUr : ∀ I, (U I).map (starRingEnd ℂ) = U I) (hHr : H.map (starRingEnd ℂ) = H) :
    chanConj (chanPhi U H) = chanPhi U H := by
  funext X
  ext I J
  simp only [chanConj, chanPhi, Matrix.map_apply]
  have e1 : starRingEnd ℂ (U I * H * X.map (starRingEnd ℂ) * H * (U J)ᴴ).trace =
      (U I * H * X * H * (U J)ᴴ).trace := by
    rw [← trace_map_c]
    simp only [map_mul_c, map_ct_c, hUr, hHr, map_map_c]
  have e2 : starRingEnd ℂ ((1 - H * H) * X.map (starRingEnd ℂ)).trace = ((1 - H * H) * X).trace := by
    rw [← trace_map_c]
    simp only [map_mul_c, map_sub_c, map_one_c, hHr, map_map_c]
  rw [map_mul, map_add, e1]
  split_ifs
  · rw [e2]; simp
  · simp

section TaddSec
variable {Q : ℕ} [NeZero Q]

def permM (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q) : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ :=
  fun x y => if x = g y then 1 else 0

lemma permM_conj (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q) (A : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ)
    (x y : ZMod Q × ZMod Q) : (permM g * A * (permM g)ᴴ) x y = A (g.symm x) (g.symm y) := by
  have hiff : ∀ x z : ZMod Q × ZMod Q, (x = g z) ↔ (z = g.symm x) := by
    intro x z; constructor <;> intro h <;> subst h <;> simp
  have hs : ∀ (c : Prop) [Decidable c], star (if c then (1 : ℂ) else 0) = if c then 1 else 0 := by
    intro c _; split_ifs <;> simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permM, hiff]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hs,
    mul_ite, mul_one, mul_zero]

lemma permM_unitary (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q) :
    permM g ∈ Matrix.unitaryGroup (ZMod Q × ZMod Q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have h := permM_conj g 1
  rw [Matrix.mul_one] at h
  ext x y
  rw [h, Matrix.one_apply, Matrix.one_apply]
  simp

lemma permM_real (g : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q) :
    (permM g).map (starRingEnd ℂ) = permM g := by
  ext x y; simp only [Matrix.map_apply, permM]; split_ifs <;> simp

def gBA : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q where
  toFun y := (y.1 + 2 * y.2, y.2)
  invFun x := (x.1 - 2 * x.2, x.2)
  left_inv y := by ext <;> simp
  right_inv x := by ext <;> simp

def gAB : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q where
  toFun y := (y.1, y.2 + 2 * y.1)
  invFun x := (x.1, x.2 - 2 * x.1)
  left_inv y := by ext <;> simp
  right_inv x := by ext <;> simp

def gBAi : ZMod Q × ZMod Q ≃ ZMod Q × ZMod Q where
  toFun y := (y.1 - 2 * y.2, y.2)
  invFun x := (x.1 + 2 * x.2, x.2)
  left_inv y := by ext <;> simp
  right_inv x := by ext <;> simp

lemma Tadd_eq (M : ℕ) (i : Fin M) :
    Tadd Q M i = permM gBA ^ (i : ℕ) * permM gAB * permM gBAi ^ (i : ℕ) := rfl

lemma Tadd_unitary (M : ℕ) (i : Fin M) : Tadd Q M i ∈ Matrix.unitaryGroup (ZMod Q × ZMod Q) ℂ := by
  rw [Tadd_eq]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.pow_mem _ (permM_unitary _) _)
    (permM_unitary _)) (Submonoid.pow_mem _ (permM_unitary _) _)

lemma Tadd_real (M : ℕ) (i : Fin M) : (Tadd Q M i).map (starRingEnd ℂ) = Tadd Q M i := by
  have h : ∀ A : Matrix (ZMod Q × ZMod Q) (ZMod Q × ZMod Q) ℂ,
      A.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix A := fun A => rfl
  rw [h, Tadd_eq, map_mul, map_mul, map_pow, map_pow, ← h, ← h, ← h, permM_real, permM_real,
    permM_real]

end TaddSec

section FSec
variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma trace_sq_herm (W : Matrix κ κ ℂ) (hW : W.IsHermitian) :
    (W * W).trace.re = ∑ I, ∑ J, ‖W I J‖ ^ 2 := by
  have hs : ∀ I J, W J I = star (W I J) := by
    intro I J
    have h := congrFun (congrFun hW.eq J) I
    rw [Matrix.conjTranspose_apply] at h
    exact h.symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
  rw [hs I J, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma Wset_finite (C1 : ℝ) : (Wset κ C1).Finite := by
  set B : ℝ := C1 * (Fintype.card κ : ℝ) ^ 2 with hB
  obtain ⟨N, hN⟩ : ∃ N : ℕ, B ≤ (N : ℝ) := exists_nat_ge B
  set T : Set ℂ := (fun p : ℤ × ℤ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
    ((Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) with hT
  have hTfin : T.Finite := (Finset.finite_toSet _).image _
  have hsub : Wset κ C1 ⊆ Set.pi Set.univ (fun _ : κ => Set.pi Set.univ (fun _ : κ => T)) := by
    intro W hW
    obtain ⟨hH, hd, hint, hpos, hle⟩ := hW
    intro I _ J _
    obtain ⟨a, b, hab⟩ := hint I J
    have hnorm : ‖W I J‖ ^ 2 ≤ B := by
      rw [← hB] at hle
      rw [trace_sq_herm W hH] at hle
      have h1 : ‖W I J‖ ^ 2 ≤ ∑ J', ‖W I J'‖ ^ 2 :=
        Finset.single_le_sum (f := fun J' => ‖W I J'‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ J)
      have h2 : ∑ J', ‖W I J'‖ ^ 2 ≤ ∑ I', ∑ J', ‖W I' J'‖ ^ 2 :=
        Finset.single_le_sum (f := fun I' => ∑ J', ‖W I' J'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ I)
      linarith
    have hn2 : ‖W I J‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      rw [hab, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    have ha : (a : ℝ) ^ 2 ≤ N := by nlinarith [sq_nonneg (b : ℝ)]
    have hb : (b : ℝ) ^ 2 ≤ N := by nlinarith [sq_nonneg (a : ℝ)]
    have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ N ∨ (N : ℝ) = 0 := by
        rcases Nat.eq_zero_or_pos N with h | h
        · right; simp [h]
        · left; exact_mod_cast h
      rcases this with h | h
      · nlinarith
      · rw [h]; norm_num
    have ha' : |a| ≤ N := by
      have : (|a| : ℝ) ≤ N := by
        have h3 : (|a| : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by rw [sq_abs]; linarith
        by_contra hc
        push_neg at hc
        nlinarith [abs_nonneg (a : ℝ), Nat.cast_nonneg (α := ℝ) N]
      exact_mod_cast this
    have hb' : |b| ≤ N := by
      have : (|b| : ℝ) ≤ N := by
        have h3 : (|b| : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by rw [sq_abs]; linarith
        by_contra hc
        push_neg at hc
        nlinarith [abs_nonneg (b : ℝ), Nat.cast_nonneg (α := ℝ) N]
      exact_mod_cast this
    refine ⟨(a, b), ?_, hab.symm⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
    exact ⟨abs_le.mp ha', abs_le.mp hb'⟩
  exact (Set.Finite.pi (fun _ => Set.Finite.pi (fun _ => hTfin))).subset hsub

lemma opA_herm (U : κ → Matrix ι ι ℂ) (W : Matrix κ κ ℂ) (hW : W.IsHermitian) :
    (opA U W)ᴴ = opA U W := by
  have hs : ∀ I J, star (W I J) = W J I := by
    intro I J
    have h := congrFun (congrFun hW.eq J) I
    rw [Matrix.conjTranspose_apply] at h
    exact h
  unfold opA
  rw [Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun J _ => Finset.sum_congr rfl (fun I _ => ?_))
  by_cases h : J = I
  · subst h; simp
  · rw [if_neg (fun e => h e.symm), if_neg h, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hs]

/-- The summand of `F`. -/
noncomputable def term (U : κ → Matrix ι ι ℂ) (C2 : ℝ) (L : ℕ) (V : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  ((((C2 * (Fintype.card κ : ℝ)) : ℝ) : ℂ)⁻¹ • opA U V) ^ (2 * L)

lemma term_psd (U : κ → Matrix ι ι ℂ) (C2 : ℝ) (L : ℕ) (V : Matrix κ κ ℂ) (hV : V.IsHermitian) :
    (term U C2 L V).PosSemidef := by
  set X := (((C2 * (Fintype.card κ : ℝ)) : ℝ) : ℂ)⁻¹ • opA U V with hX
  have hXH : Xᴴ = X := by
    rw [hX, Matrix.conjTranspose_smul, opA_herm U V hV, star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
  have h1 : term U C2 L V = (X ^ L)ᴴ * X ^ L := by
    rw [term, ← hX, Matrix.conjTranspose_pow, hXH, ← pow_add, two_mul]
  rw [h1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma Fop_eq (U : κ → Matrix ι ι ℂ) (C1 C2 : ℝ) (L : ℕ) :
    Fop U C1 C2 L = ∑ V ∈ (Wset_finite (κ := κ) C1).toFinset, term U C2 L V := by
  unfold Fop
  rw [finsum_mem_eq_finite_toFinset_sum _ (Wset_finite C1)]
  rfl

lemma Fop_psd (U : κ → Matrix ι ι ℂ) (C1 C2 : ℝ) (L : ℕ) : (Fop U C1 C2 L).PosSemidef := by
  rw [Fop_eq]
  refine Matrix.posSemidef_sum _ (fun V hV => term_psd U C2 L V ?_)
  rw [Set.Finite.mem_toFinset] at hV
  exact hV.1

lemma hc_mul {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ) :
    hS.cfc g * hS.cfc h = hS.cfc (fun x => g x * h x) := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hU : star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hS.eigenvectorUnitary.2
  calc (hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ) *
        ((hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ h ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ))
      = (hS.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) *
        (star (hS.eigenvectorUnitary : Matrix ι ι ℂ) * (hS.eigenvectorUnitary : Matrix ι ι ℂ)) *
        diagonal (RCLike.ofReal ∘ h ∘ hS.eigenvalues) *
        star (hS.eigenvectorUnitary : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
        congr 3
        funext i
        simp

lemma hc_congr {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ)
    (hgh : ∀ i, g (hS.eigenvalues i) = h (hS.eigenvalues i)) : hS.cfc g = hS.cfc h := by
  simp only [Matrix.IsHermitian.cfc]
  congr 2
  funext i
  simp [hgh i]

lemma hc_id {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun x => x) = S := by
  rw [← hS.cfc_eq]
  exact cfc_id' ℝ S hS

lemma hc_one {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun _ => 1) = 1 := by
  rw [← hS.cfc_eq]
  exact cfc_const_one ℝ S hS

lemma hc_zero {S : Matrix ι ι ℂ} (hS : S.IsHermitian) : hS.cfc (fun _ => 0) = 0 := by
  rw [← hS.cfc_eq]
  exact cfc_const_zero ℝ S

lemma hc_herm {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g : ℝ → ℝ) : (hS.cfc g)ᴴ = hS.cfc g := by
  rw [← hS.cfc_eq]
  exact (cfc_predicate g S).star_eq

lemma hc_psd {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g : ℝ → ℝ)
    (hg : ∀ i, 0 ≤ g (hS.eigenvalues i)) : (hS.cfc g).PosSemidef := by
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hD : (diagonal (RCLike.ofReal ∘ g ∘ hS.eigenvalues) : Matrix ι ι ℂ).PosSemidef := by
    refine Matrix.PosSemidef.diagonal ?_
    intro i
    show (0 : ℂ) ≤ ((g (hS.eigenvalues i) : ℝ) : ℂ)
    exact Complex.zero_le_real.mpr (hg i)
  have := hD.mul_mul_conjTranspose_same (hS.eigenvectorUnitary : Matrix ι ι ℂ)
  rwa [← Matrix.star_eq_conjTranspose] at this


lemma hc_sub {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (g h : ℝ → ℝ) :
    hS.cfc g - hS.cfc h = hS.cfc (fun x => g x - h x) := by
  simp only [Matrix.IsHermitian.cfc]
  rw [← map_sub, diagonal_sub]
  congr 2
  funext i
  simp

lemma hc_smul {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (c : ℝ) (g : ℝ → ℝ) :
    (c : ℂ) • hS.cfc g = hS.cfc (fun x => c * g x) := by
  simp only [Matrix.IsHermitian.cfc]
  rw [← map_smul, ← diagonal_smul]
  congr 2
  funext i
  simp

lemma eig_ge_one (F : Matrix ι ι ℂ) (hF : F.PosSemidef) (hY : (1 + F).IsHermitian) (i : ι) :
    1 ≤ hY.eigenvalues i := by
  rw [hY.eigenvalues_eq i, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, map_add]
  have h1 : RCLike.re (star ⇑(hY.eigenvectorBasis i) ⬝ᵥ ⇑(hY.eigenvectorBasis i)) = 1 := by
    have hn : ‖hY.eigenvectorBasis i‖ = 1 := hY.eigenvectorBasis.orthonormal.1 i
    have h2 := EuclideanSpace.inner_eq_star_dotProduct (hY.eigenvectorBasis i) (hY.eigenvectorBasis i)
    rw [dotProduct_comm] at h2
    rw [← h2, inner_self_eq_norm_sq_to_K, hn]
    simp
  have h3 := hF.re_dotProduct_nonneg (hY.eigenvectorBasis i)
  linarith

open scoped MatrixOrder Matrix.Norms.L2Operator in

lemma opA_conj (U : κ → Matrix ι ι ℂ) (hUr : ∀ I, (U I).map (starRingEnd ℂ) = U I)
    (V : Matrix κ κ ℂ) : (opA U V).map (starRingEnd ℂ) = opA U (V.map (starRingEnd ℂ)) := by
  have hUe : ∀ I a b, starRingEnd ℂ (U I a b) = U I a b := by
    intro I a b
    have h := congrFun (congrFun (hUr I) a) b
    simpa [Matrix.map_apply] using h
  ext a b
  simp only [opA, Matrix.map_apply, Matrix.sum_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  split_ifs with h
  · simp
  · simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
      map_mul, map_sum, Complex.star_def, Complex.conj_conj, hUe]

lemma term_conj (U : κ → Matrix ι ι ℂ) (hUr : ∀ I, (U I).map (starRingEnd ℂ) = U I) (C2 : ℝ)
    (L : ℕ) (V : Matrix κ κ ℂ) :
    (term U C2 L V).map (starRingEnd ℂ) = term U C2 L (V.map (starRingEnd ℂ)) := by
  have h : ∀ A : Matrix ι ι ℂ, A.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix A := fun A => rfl
  unfold term
  rw [h, map_pow, ← h]
  congr 1
  rw [← opA_conj U hUr V]
  ext a b
  simp [Matrix.map_apply, Matrix.smul_apply]

lemma Wset_conj (C1 : ℝ) (V : Matrix κ κ ℂ) (hV : V ∈ Wset κ C1) :
    V.map (starRingEnd ℂ) ∈ Wset κ C1 := by
  obtain ⟨hH, hd, hint, hpos, hle⟩ := hV
  have htr : ((V.map (starRingEnd ℂ)) * (V.map (starRingEnd ℂ))).trace.re = (V * V).trace.re := by
    rw [← map_mul_c, trace_map_c]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, ← map_ct_c, hH.eq]
  · intro I; simp [hd I]
  · intro I J
    obtain ⟨a, b, hab⟩ := hint I J
    refine ⟨a, -b, ?_⟩
    simp only [Matrix.map_apply, hab, map_add, map_mul, map_intCast, Complex.conj_I]
    push_cast; ring
  · rw [htr]; exact hpos
  · rw [htr]; exact hle

lemma Fop_real (U : κ → Matrix ι ι ℂ) (hUr : ∀ I, (U I).map (starRingEnd ℂ) = U I)
    (C1 C2 : ℝ) (L : ℕ) : (Fop U C1 C2 L).map (starRingEnd ℂ) = Fop U C1 C2 L := by
  have h : ∀ A : Matrix ι ι ℂ, A.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix A := fun A => rfl
  rw [Fop_eq, h, map_sum]
  simp only [← h, term_conj U hUr]
  refine Finset.sum_nbij' (fun V => V.map (starRingEnd ℂ)) (fun V => V.map (starRingEnd ℂ))
    ?_ ?_ ?_ ?_ ?_
  · intro V hV
    rw [Set.Finite.mem_toFinset] at hV ⊢
    exact Wset_conj C1 V hV
  · intro V hV
    rw [Set.Finite.mem_toFinset] at hV ⊢
    exact Wset_conj C1 V hV
  · intro V _; exact map_map_c V
  · intro V _; exact map_map_c V
  · intro V _; rfl

lemma hop_facts (F : Matrix ι ι ℂ) (hF : F.PosSemidef) (hFr : F.map (starRingEnd ℂ) = F)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (Hop γ F).PosSemidef ∧ (1 - Hop γ F).PosSemidef ∧
      Hop γ F * Hop γ F = (γ : ℂ) • (1 + F)⁻¹ ∧ (Hop γ F).map (starRingEnd ℂ) = Hop γ F := by
  have hY : (1 + F).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hF.1.eq]
  set f : ℝ → ℝ := fun x => Real.sqrt γ * (Real.sqrt x)⁻¹ with hf
  have hHeq : Hop γ F = hY.cfc f := by
    unfold Hop SuperaddPerm.hermFun
    rw [dif_pos hY]
  have hev := eig_ge_one F hF hY
  have hsg : Real.sqrt γ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hγ0.le hγ1
  have hfpos : ∀ i, 0 ≤ f (hY.eigenvalues i) := by
    intro i; simp only [hf]; positivity
  have hfle : ∀ i, f (hY.eigenvalues i) ≤ 1 := by
    intro i
    simp only [hf]
    have h1 : 1 ≤ Real.sqrt (hY.eigenvalues i) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (hev i)
    have h2 : (Real.sqrt (hY.eigenvalues i))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h3 : 0 ≤ (Real.sqrt (hY.eigenvalues i))⁻¹ := by positivity
    nlinarith [Real.sqrt_nonneg γ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hHeq]; exact hc_psd hY f hfpos
  · have h1 : (1 : Matrix ι ι ℂ) - hY.cfc f = hY.cfc (fun x => 1 - f x) := by
      have := hc_sub hY (fun _ => 1) f
      rw [hc_one] at this
      exact this
    rw [hHeq, h1]
    exact hc_psd hY _ (fun i => by linarith [hfle i])
  · have hinv : (1 + F)⁻¹ = hY.cfc (fun x => x⁻¹) := by
      apply Matrix.inv_eq_left_inv
      have hid : hY.cfc (fun x => x) = 1 + F := hc_id hY
      calc hY.cfc (fun x => x⁻¹) * (1 + F) = hY.cfc (fun x => x⁻¹) * hY.cfc (fun x => x) := by
            rw [hid]
        _ = hY.cfc (fun _ => 1) := by
            rw [hc_mul]
            apply hc_congr
            intro i
            have := hev i
            field_simp
        _ = 1 := hc_one hY
    rw [hinv, hc_smul, hHeq, hc_mul]
    apply hc_congr
    intro i
    have h0 : 0 < hY.eigenvalues i := by linarith [hev i]
    simp only [hf]
    have e1 : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ0.le
    have e2 : (Real.sqrt (hY.eigenvalues i))⁻¹ * (Real.sqrt (hY.eigenvalues i))⁻¹ =
        (hY.eigenvalues i)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt h0.le]
    calc Real.sqrt γ * (Real.sqrt (hY.eigenvalues i))⁻¹ *
          (Real.sqrt γ * (Real.sqrt (hY.eigenvalues i))⁻¹)
        = (Real.sqrt γ * Real.sqrt γ) * ((Real.sqrt (hY.eigenvalues i))⁻¹ *
          (Real.sqrt (hY.eigenvalues i))⁻¹) := by ring
      _ = γ * (hY.eigenvalues i)⁻¹ := by rw [e1, e2]
  · have hYr : (1 + F).map (starRingEnd ℂ) = 1 + F := by
      have h : ∀ A : Matrix ι ι ℂ, A.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix A :=
        fun A => rfl
      rw [h, map_add, map_one, ← h, hFr]
    rw [hHeq]
    exact cfc_real (1 + F) hY hYr f

end FSec

lemma alg21 (k : ℕ) (hk : 2 ≤ k) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    entRho k s = 2 * Real.log k - dk k s := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have ha : 0 < 1 + s * ((k : ℝ) - 1) := by nlinarith
  have hb : 0 < 1 - s := by linarith
  unfold entRho dk
  simp only [Real.negMulLog]
  rw [Real.log_div ha.ne' (by positivity), Real.log_div hb.ne' (by positivity),
    Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
  rw [show 1 + ((k : ℝ) - 1) * s = 1 + s * ((k : ℝ) - 1) by ring]
  field_simp
  ring

end NA

open NA in
theorem solution (q k L : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) (hL : 1 ≤ L)
    (C1 C2 γ ε : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) :
    (2 < C1 →
      Real.log k - Real.log (1 + (C2 / (Real.sqrt C1 - Real.sqrt 2)) ^ 2 * γ ^ 2 / (k : ℝ)) ≤
        hmin (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))) ∧
    entRho k (sPar γ ε) = 2 * Real.log k - dk k (sPar γ ε) ∧
    ((Fop (Tadd (2 ^ q) k) C1 C2 L).trace.re ≤ ((2 : ℝ) ^ q) ^ 2 * ε →
      hmin (QFairEx.kronMap (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))
          (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))) ≤
        entRho k (sPar γ ε)) ∧
    (2 < C1 → (Fop (Tadd (2 ^ q) k) C1 C2 L).trace.re ≤ ((2 : ℝ) ^ q) ^ 2 * ε →
      2 * Real.log (1 + (C2 / (Real.sqrt C1 - Real.sqrt 2)) ^ 2 * γ ^ 2 / (k : ℝ)) <
        dk k (sPar γ ε) →
      hmin (QFairEx.kronMap (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))
          (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))) <
        2 * hmin (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))) := by
  set U := Tadd (2 ^ q) k with hUdef
  set F := Fop U C1 C2 L with hFdef
  set H := Hop γ F with hHdef
  have hU : ∀ I, U I ∈ Matrix.unitaryGroup (ZMod (2 ^ q) × ZMod (2 ^ q)) ℂ := fun I => Tadd_unitary k I
  have hUr : ∀ I, (U I).map (starRingEnd ℂ) = U I := fun I => Tadd_real k I
  have hF : F.PosSemidef := Fop_psd U C1 C2 L
  have hFr : F.map (starRingEnd ℂ) = F := Fop_real U hUr C1 C2 L
  obtain ⟨hH0, hH1, hHH, hHr⟩ := hop_facts F hF hFr γ hγ0 hγ1
  have hcard : Fintype.card (ZMod (2 ^ q) × ZMod (2 ^ q)) = (2 ^ q) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have hn : 2 ≤ Fintype.card (ZMod (2 ^ q) × ZMod (2 ^ q)) := by
    rw [hcard]
    have : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    nlinarith
  have hk' : 2 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin]; exact hk
  have hs0 : 0 < sPar γ ε := by unfold sPar; positivity
  have hs1 : sPar γ ε < 1 := by
    unfold sPar
    rw [div_lt_one (by positivity)]
    nlinarith
  -- (19)
  have h19 : 2 < C1 →
      Real.log k - Real.log (1 + (C2 / (Real.sqrt C1 - Real.sqrt 2)) ^ 2 * γ ^ 2 / (k : ℝ)) ≤
        hmin (chanPhi U H) := by
    intro hC1'
    have hsq : Real.sqrt 2 < Real.sqrt C1 := Real.sqrt_lt_sqrt (by norm_num) hC1'
    have hC : 0 < C2 / (Real.sqrt C1 - Real.sqrt 2) := div_pos hC2 (by linarith)
    have h26 : ∀ W : Matrix (Fin k) (Fin k) ℂ, IsZeroDiagHerm W →
        SuperaddPerm.opNorm (H * opA U W * H) ≤ C2 / (Real.sqrt C1 - Real.sqrt 2) * γ * hsNorm W := by
      intro W hW
      have := proposition_2 hn hk' U hU C1 C2 γ hC1' hC2 hγ0 L hL W hW
      rw [hHdef, hFdef]
      calc _ ≤ C2 * γ / (Real.sqrt C1 - Real.sqrt 2) * hsNorm W := this
        _ = C2 / (Real.sqrt C1 - Real.sqrt 2) * γ * hsNorm W := by ring
    have h3 := (lemma_3 hn hk' U hU H hH0 hH1 (C2 / (Real.sqrt C1 - Real.sqrt 2)) γ hC hγ0 hγ1
      h26).2
    simpa only [Fintype.card_fin] using h3
  -- (21)
  have h21 : entRho k (sPar γ ε) = 2 * Real.log k - dk k (sPar γ ε) := alg21 k hk _ hs0 hs1
  -- (20)
  have h20 : F.trace.re ≤ ((2 : ℝ) ^ q) ^ 2 * ε →
      hmin (QFairEx.kronMap (chanPhi U H) (chanPhi U H)) ≤ entRho k (sPar γ ε) := by
    intro htr
    have htr' : F.trace.re / (Fintype.card (ZMod (2 ^ q) × ZMod (2 ^ q)) : ℝ) ≤ ε := by
      rw [hcard]
      push_cast
      rw [div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨h1, h2⟩ := lemma_4 hn hk' U hU H F hH0 γ ε hF hγ0 hγ1 hε hHH htr'
    rw [chanConj_eq U H hUr hHr] at h1 h2
    rw [Fintype.card_fin] at h2
    exact h1.trans h2
  refine ⟨h19, h21, h20, ?_⟩
  intro hC1' htr hlt
  have a := h19 hC1'
  have b := h20 htr
  rw [h21] at b
  linarith

