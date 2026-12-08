-- Prove2me | solution 1 for LinSysAmp.lemma_4_5_spectral
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:22:51.649394+00:00
-- url     : https://prove2.me/submissions/59fe8941-132d-4117-969a-68da2f4171b5

import Mathlib
import Definitions.hex_e8.hex_da.Def_LinSysAmp_MarkovNotions
import Definitions.hex_8a.hex_bd.Def_LinSysAmp_rankUpdate
import Theorems.hex_eb.hex_68.Thm_LinSysAmp_lemma_4_5_accept

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix

namespace LS45
open LinSysAmp

section fourier
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {a b : ℕ}

/-- Frobenius pairing -/
def ip (C A : Matrix (Fin a) (Fin b) F) : F := ∑ i, ∑ j, C i j * A i j

/-- the character `χ_C` -/
def ch (ψ : AddChar F ℂ) (C A : Matrix (Fin a) (Fin b) F) : ℂ := ψ (ip C A)

lemma ip_comm (C A : Matrix (Fin a) (Fin b) F) : ip C A = ip A C := by
  simp [ip, mul_comm]

lemma ip_add (C A B : Matrix (Fin a) (Fin b) F) : ip C (A + B) = ip C A + ip C B := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma ip_neg (C A : Matrix (Fin a) (Fin b) F) : ip C (-A) = -ip C A := by
  simp [ip]

lemma ip_zero (C : Matrix (Fin a) (Fin b) F) : ip C 0 = 0 := by
  simp [ip]

lemma ch_add (ψ : AddChar F ℂ) (C A B : Matrix (Fin a) (Fin b) F) :
    ch ψ C (A + B) = ch ψ C A * ch ψ C B := by
  unfold ch
  rw [ip_add, AddChar.map_add_eq_mul]

lemma ch_zero (ψ : AddChar F ℂ) (C : Matrix (Fin a) (Fin b) F) : ch ψ C 0 = 1 := by
  unfold ch
  rw [ip_zero, AddChar.map_zero_eq_one]

lemma ch_zero_left (ψ : AddChar F ℂ) (A : Matrix (Fin a) (Fin b) F) : ch ψ 0 A = 1 := by
  unfold ch
  rw [ip_comm, ip_zero, AddChar.map_zero_eq_one]

lemma ch_add_left (ψ : AddChar F ℂ) (C D A : Matrix (Fin a) (Fin b) F) :
    ch ψ (C + D) A = ch ψ C A * ch ψ D A := by
  unfold ch
  rw [ip_comm, ip_add, AddChar.map_add_eq_mul, ip_comm A C, ip_comm A D]

lemma ch_neg (ψ : AddChar F ℂ) (C A : Matrix (Fin a) (Fin b) F) :
    ch ψ C (-A) = (starRingEnd ℂ) (ch ψ C A) := by
  unfold ch
  rw [ip_neg, AddChar.map_neg_eq_conj]

lemma ch_comm (ψ : AddChar F ℂ) (C A : Matrix (Fin a) (Fin b) F) : ch ψ C A = ch ψ A C := by
  unfold ch
  rw [ip_comm]

/-- orthogonality over matrices -/
lemma orth (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (X : Matrix (Fin a) (Fin b) F) :
    ∑ C : Matrix (Fin a) (Fin b) F, ch ψ C X =
      if X = 0 then (Fintype.card (Matrix (Fin a) (Fin b) F) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp [ch_zero]
  · let φ : AddChar (Matrix (Fin a) (Fin b) F) ℂ :=
      { toFun := fun C => ch ψ C X
        map_zero_eq_one' := ch_zero_left ψ X
        map_add_eq_mul' := fun C D => ch_add_left ψ C D X }
    have hφ : φ ≠ 1 := by
      obtain ⟨c, hc⟩ := AddChar.ne_one_iff.mp hψ
      obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h (Matrix.ext hcon)
      refine AddChar.ne_one_iff.mpr
        ⟨Matrix.of fun a' b' => if a' = i ∧ b' = j then c / X i j else 0, ?_⟩
      show ch ψ (Matrix.of fun a' b' => if a' = i ∧ b' = j then c / X i j else 0) X ≠ 1
      unfold ch ip
      have : ∑ i', ∑ j', (Matrix.of fun a' b' => if a' = i ∧ b' = j then c / X i j else 0) i' j' *
          X i' j' = c := by
        simp only [Matrix.of_apply, ite_mul, zero_mul]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp [div_mul_cancel₀ _ hij]
        · intro b' _ hb; simp [hb]
        · simp
        · intro a' _ ha'; simp [ha']
        · simp
      rw [this]
      exact hc
    exact AddChar.sum_eq_zero_of_ne_one hφ

/-- the transform -/
noncomputable def fh (ψ : AddChar F ℂ) (f : Matrix (Fin a) (Fin b) F → ℝ)
    (C : Matrix (Fin a) (Fin b) F) : ℂ := ∑ A, (f A : ℂ) * ch ψ C A

lemma quad (ψ : AddChar F ℂ) (f : Matrix (Fin a) (Fin b) F → ℝ)
    (w : Matrix (Fin a) (Fin b) F → ℂ) (G : Matrix (Fin a) (Fin b) F → ℂ)
    (hG : ∀ D : Matrix (Fin a) (Fin b) F, ∑ C, w C * ch ψ C D = G D) :
    ∑ C, w C * (fh ψ f C * (starRingEnd ℂ) (fh ψ f C)) =
      ∑ A, ∑ B, (f A : ℂ) * (f B : ℂ) * G (A - B) := by
  have e : ∀ C : Matrix (Fin a) (Fin b) F, w C * (fh ψ f C * (starRingEnd ℂ) (fh ψ f C)) =
      ∑ A, ∑ B, (f A : ℂ) * (f B : ℂ) * (w C * ch ψ C (A - B)) := by
    intro C
    unfold fh
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← ch_neg, sub_eq_add_neg, ch_add]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.mul_sum, hG]

lemma parseval (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (f : Matrix (Fin a) (Fin b) F → ℝ) :
    ∑ C, ‖fh ψ f C‖ ^ 2 = (Fintype.card (Matrix (Fin a) (Fin b) F) : ℝ) * ∑ A, f A ^ 2 := by
  have h := quad ψ f (fun _ => 1)
    (fun D => if D = 0 then (Fintype.card (Matrix (Fin a) (Fin b) F) : ℂ) else 0)
    (fun D => by simp only [one_mul]; exact orth ψ hψ D)
  have h2 : ((∑ C, ‖fh ψ f C‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card (Matrix (Fin a) (Fin b) F) : ℝ) * ∑ A, f A ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.mul_conj']
    simp only [one_mul] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_eq_single A]
    · rw [sub_self, if_pos rfl]; ring
    · intro B _ hB
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hB)), mul_zero]
    · simp
  exact_mod_cast h2

lemma fh_zero (ψ : AddChar F ℂ) (f : Matrix (Fin a) (Fin b) F → ℝ) :
    fh ψ f 0 = ∑ A, (f A : ℂ) := by
  simp [fh, ch_zero_left]

lemma exists_psi : ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (α := F) (a := 1)).mpr one_ne_zero
  exact ⟨ψ, AddChar.ne_one_iff.mpr ⟨1, hψ⟩⟩

lemma card_mat : Fintype.card (Matrix (Fin a) (Fin b) F) = Fintype.card F ^ (a * b) := by
  rw [← Nat.card_eq_fintype_card]
  show Nat.card (Fin a → Fin b → F) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

end fourier

section rankk
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

local notation "Mt" => Matrix (Fin n) (Fin n) F
local notation "Mnk" => Matrix (Fin n) (Fin k) F

lemma ip_rank (C : Mt) (U V : Mnk) : ip C (U * Vᵀ) = ip (C * V) U := by
  simp only [ip, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

/-- size of the kernel of `v ↦ C v` -/
lemma ker_card (C : Mt) :
    (Finset.univ.filter fun v : Fin n → F => C *ᵥ v = 0).card * Fintype.card F ^ C.rank =
      Fintype.card F ^ n := by
  have h1 : (Finset.univ.filter fun v : Fin n → F => C *ᵥ v = 0).card =
      Nat.card (LinearMap.ker C.mulVecLin) :=
    (Nat.subtype_card _ (by simp [LinearMap.mem_ker])).symm
  have h2 := Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker C.mulVecLin)
  have h3 := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3
  have h4 : C.rank = Module.finrank F (LinearMap.range C.mulVecLin) := rfl
  rw [h1, h2, h4, Nat.card_eq_fintype_card, ← pow_add, add_comm, h3]

/-- size of the kernel of `V ↦ C V` -/
lemma kerK_card (C : Mt) :
    (Finset.univ.filter fun V : Mnk => C * V = 0).card * Fintype.card F ^ (k * C.rank) =
      Fintype.card F ^ (n * k) := by
  have h1 : (Finset.univ.filter fun V : Mnk => C * V = 0).card =
      (Fintype.piFinset fun _ : Fin k => Finset.univ.filter fun v : Fin n → F => C *ᵥ v = 0).card := by
    refine Finset.card_nbij' (fun V l i => V i l) (fun c => Matrix.of fun i l => c l i) ?_ ?_ ?_ ?_
    · intro V hV
      have hV' : C * V = 0 := by simpa using hV
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro l
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext i
      have := congrFun (congrFun hV' i) l
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    · intro c hc
      have hc' : ∀ l, C *ᵥ c l = 0 := by
        intro l
        exact (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp (Finset.mem_coe.mp hc)) l)).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext i l
      have := congrFun (hc' l) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    · intro V _; rfl
    · intro c _; rfl
  rw [h1, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_comm k, pow_mul, ← mul_pow, ker_card, ← pow_mul]

/-- the rank-`k` additive kernel on all matrices -/
noncomputable def Pk (A B : Mt) : ℝ :=
  (((Fintype.card Mnk : ℝ)) ^ 2)⁻¹ *
    ((Finset.univ.filter fun p : Mnk × Mnk => A + p.1 * p.2ᵀ = B).card : ℝ)

lemma Pk_shift (A B : Mt) : Pk (k := k) (A - B) 0 = Pk (k := k) A B := by
  unfold Pk
  congr 3
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    have := congrArg (fun X => X + B) hp
    simp only [zero_add] at this
    rw [← this]; abel
  · intro hp
    rw [← hp]; abel

lemma Pk_symm (A B : Mt) : Pk (k := k) A B = Pk (k := k) B A := by
  unfold Pk
  congr 2
  refine Finset.card_bijective (fun p : Mnk × Mnk => (-p.1, p.2)) ?_ ?_
  · refine Function.bijective_iff_has_inverse.mpr ⟨fun p => (-p.1, p.2), ?_, ?_⟩ <;>
      intro p <;> simp
  · intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.neg_mul]
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [← h]; abel

lemma cMnk_pos : (0 : ℝ) < (Fintype.card Mnk : ℝ) := by exact_mod_cast Fintype.card_pos

/-- the eigen-relation for rank-`k` shifts, summed form -/
lemma eigenK (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (C D : Mt) :
    (((Fintype.card Mnk : ℂ)) ^ 2)⁻¹ * ∑ U : Mnk, ∑ V : Mnk, ch ψ C (D + U * Vᵀ) =
      ((Fintype.card F : ℂ) ^ (k * C.rank))⁻¹ * ch ψ C D := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : (Fintype.card Mnk : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∑ U : Mnk, ∑ V : Mnk, ch ψ C (D + U * Vᵀ) =
      ch ψ C D * ((Fintype.card Mnk : ℂ) *
        ((Finset.univ.filter fun V : Mnk => C * V = 0).card : ℂ)) := by
    rw [Finset.sum_comm]
    have e : ∀ V : Mnk, ∑ U : Mnk, ch ψ C (D + U * Vᵀ) =
        ch ψ C D * (if C * V = 0 then (Fintype.card Mnk : ℂ) else 0) := by
      intro V
      rw [← orth ψ hψ (C * V), Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [ch_add, ch_comm ψ U (C * V)]
      unfold ch
      rw [ip_rank]
    simp only [e, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1]
  have h2 : (((Finset.univ.filter fun V : Mnk => C * V = 0).card : ℂ)) *
      (Fintype.card F : ℂ) ^ (k * C.rank) = (Fintype.card Mnk : ℂ) := by
    rw [card_mat]
    exact_mod_cast kerK_card (k := k) C
  have hK : ((Finset.univ.filter fun V : Mnk => C * V = 0).card : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact hc h2.symm
  rw [← h2]
  field_simp

lemma walk_form (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (f : Mt → ℝ) :
    ∑ C : Mt, ((Fintype.card F : ℝ) ^ (k * C.rank))⁻¹ * ‖fh ψ f C‖ ^ 2 =
      (Fintype.card Mt : ℝ) * ∑ A, ∑ B, f A * f B * Pk (k := k) A B := by
  have hG : ∀ D : Mt, ∑ C : Mt, ((Fintype.card F : ℂ) ^ (k * C.rank))⁻¹ * ch ψ C D =
      (Fintype.card Mt : ℂ) * ((Pk (k := k) D (0 : Mt) : ℝ) : ℂ) := by
    intro D
    simp only [← eigenK (k := k) ψ hψ]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [fun U : Mnk => Finset.sum_comm (s := (Finset.univ : Finset Mt))
      (t := (Finset.univ : Finset Mnk))
      (f := fun C V => ch ψ C (D + U * Vᵀ)), orth ψ hψ]
    unfold Pk
    push_cast
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have h := quad ψ f (fun C => ((Fintype.card F : ℂ) ^ (k * C.rank))⁻¹) _ hG
  have h2 : ((∑ C : Mt, ((Fintype.card F : ℝ) ^ (k * C.rank))⁻¹ * ‖fh ψ f C‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card Mt : ℝ) * ∑ A, ∑ B, f A * f B * Pk (k := k) A B : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.mul_conj']
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Pk_shift]
    ring
  exact_mod_cast h2

lemma rank_zero_imp (C : Mt) (h : C.rank = 0) : C = 0 := by
  have h1 : Module.finrank F (LinearMap.range C.mulVecLin) = 0 := h
  have h2 := Submodule.finrank_eq_zero.mp h1
  ext i j
  have h3 : C *ᵥ (Pi.single j 1) ∈ LinearMap.range C.mulVecLin := ⟨_, rfl⟩
  rw [h2, Submodule.mem_bot] at h3
  have h4 := congrFun h3 i
  simpa using h4

lemma card_Mt_pos : (0 : ℝ) < (Fintype.card Mt : ℝ) := by exact_mod_cast Fintype.card_pos

lemma card_F_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos

lemma Pk_psd (f : Mt → ℝ) : 0 ≤ ∑ A, ∑ B, f A * f B * Pk (k := k) A B := by
  obtain ⟨ψ, hψ⟩ := exists_psi (F := F)
  have h := walk_form (k := k) ψ hψ f
  have h0 : 0 ≤ ∑ C : Mt, ((Fintype.card F : ℝ) ^ (k * C.rank))⁻¹ * ‖fh ψ f C‖ ^ 2 :=
    Finset.sum_nonneg fun C _ =>
      mul_nonneg (inv_nonneg.mpr (pow_pos card_F_pos _).le) (sq_nonneg _)
  rw [h] at h0
  exact nonneg_of_mul_nonneg_right h0 card_Mt_pos

lemma Pk_gap (hk : 1 ≤ k) (f : Mt → ℝ) (hf : ∑ A, f A = 0) :
    ∑ A, ∑ B, f A * f B * Pk (k := k) A B ≤ ((Fintype.card F : ℝ) ^ k)⁻¹ * ∑ A, f A ^ 2 := by
  obtain ⟨ψ, hψ⟩ := exists_psi (F := F)
  have hq := card_F_pos (F := F)
  have h := walk_form (k := k) ψ hψ f
  have hp := parseval ψ hψ f
  have hle : ∑ C : Mt, ((Fintype.card F : ℝ) ^ (k * C.rank))⁻¹ * ‖fh ψ f C‖ ^ 2 ≤
      ∑ C : Mt, ((Fintype.card F : ℝ) ^ k)⁻¹ * ‖fh ψ f C‖ ^ 2 := by
    refine Finset.sum_le_sum fun C _ => ?_
    by_cases hC : C = 0
    · subst hC
      have : fh ψ f 0 = 0 := by
        rw [fh_zero, ← Complex.ofReal_sum, hf, Complex.ofReal_zero]
      rw [this]
      simp
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hr : 1 ≤ C.rank := by
        by_contra hcon
        have h0 : C.rank = 0 := by omega
        exact hC (rank_zero_imp C h0)
      have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
      have h2 : (Fintype.card F : ℝ) ^ k ≤ (Fintype.card F : ℝ) ^ (k * C.rank) :=
        pow_le_pow_right₀ h1 (Nat.le_mul_of_pos_right k hr)
      exact inv_anti₀ (pow_pos hq _) h2
  rw [h, ← Finset.mul_sum, hp] at hle
  have : (Fintype.card Mt : ℝ) * ∑ A, ∑ B, f A * f B * Pk (k := k) A B ≤
      (Fintype.card Mt : ℝ) * (((Fintype.card F : ℝ) ^ k)⁻¹ * ∑ A, f A ^ 2) := by
    rw [mul_left_comm]; exact hle
  exact le_of_mul_le_mul_left this card_Mt_pos

end rankk
end LS45

namespace LS45
open LinSysAmp

section law
variable {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]

lemma law_apply (G : α → α → β) (y : β) :
    (((PMF.uniformOfFintype α).bind fun U => (PMF.uniformOfFintype α).bind fun V =>
        PMF.pure (G U V)) y).toReal =
      (((Fintype.card α : ℝ)) ^ 2)⁻¹ *
        ((Finset.univ.filter fun p : α × α => G p.1 p.2 = y).card : ℝ) := by
  have h : ((PMF.uniformOfFintype α).bind fun U => (PMF.uniformOfFintype α).bind fun V =>
        PMF.pure (G U V)) y =
      ((Fintype.card α : ENNReal))⁻¹ * ((Fintype.card α : ENNReal))⁻¹ *
        ((Finset.univ.filter fun p : α × α => G p.1 p.2 = y).card : ENNReal) := by
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype]
    simp only [← Finset.mul_sum]
    rw [mul_assoc]
    congr 2
    rw [← Finset.sum_product', Finset.univ_product_univ, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : G p.1 p.2 = y
    · simp [hp]
    · have : ¬ y = G p.1 p.2 := fun h' => hp h'.symm
      simp [hp, this]
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, sq, mul_inv]

end law

section ident
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}

local notation "Mt" => Matrix (Fin n) (Fin n) F
local notation "Mnk" => Matrix (Fin n) (Fin k) F

/-- the outcome of an update -/
noncomputable def upd (U V : Mnk) : Option (Matrix (Fin n) (Fin n) F) :=
  if (1 + Vᵀ * U).det ≠ 0 then some (1 + U * Vᵀ) else none

lemma ud_eq : updateDist n k F = (PMF.uniformOfFintype Mnk).bind fun U =>
    (PMF.uniformOfFintype Mnk).bind fun V => PMF.pure (upd U V) := rfl

lemma ud_map_eq (φ : Option (Matrix (Fin n) (Fin n) F) → Option (Matrix (Fin n) (Fin n) F)) :
    (updateDist n k F).map φ = (PMF.uniformOfFintype Mnk).bind fun U =>
      (PMF.uniformOfFintype Mnk).bind fun V => PMF.pure (φ (upd U V)) := by
  rw [ud_eq]
  simp only [PMF.map_bind, PMF.pure_map]

lemma Kk_eq (M M' : InvMat n F) : Kk n k F M M' =
    (((Fintype.card Mnk : ℝ)) ^ 2)⁻¹ *
      ((Finset.univ.filter fun p : Mnk × Mnk =>
        (upd p.1 p.2).map (fun R => R * M.1) = some M'.1).card : ℝ) / (1 - ek n k F) := by
  unfold Kk
  rw [ud_map_eq, law_apply]


lemma count_eq (M M' : InvMat n F) :
    (Finset.univ.filter fun p : Mnk × Mnk =>
        (upd p.1 p.2).map (fun R => R * M.1) = some M'.1).card =
      (Finset.univ.filter fun p : Mnk × Mnk => M.1 + p.1 * p.2ᵀ = M'.1).card := by
  have hu : IsUnit (M.1ᵀ).det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr M.2
  refine Finset.card_bijective (fun p : Mnk × Mnk => (p.1, M.1ᵀ * p.2)) ?_ ?_
  · refine Function.bijective_iff_has_inverse.mpr ⟨fun p => (p.1, (M.1ᵀ)⁻¹ * p.2), ?_, ?_⟩
    · intro p
      show (p.1, (M.1ᵀ)⁻¹ * (M.1ᵀ * p.2)) = p
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    · intro p
      show (p.1, M.1ᵀ * ((M.1ᵀ)⁻¹ * p.2)) = p
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  · intro p
    have key : (1 + p.1 * p.2ᵀ) * M.1 = M.1 + p.1 * (M.1ᵀ * p.2)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.add_mul, Matrix.one_mul,
        Matrix.mul_assoc]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← key]
    by_cases hp : (1 + p.2ᵀ * p.1).det ≠ 0
    · have hupd : upd p.1 p.2 = some (1 + p.1 * p.2ᵀ) := if_pos hp
      rw [hupd]
      simp
    · have hupd : upd p.1 p.2 = none := if_neg hp
      rw [hupd]
      simp only [Option.map_none, reduceCtorEq, false_iff]
      intro h
      apply hp
      have hd : ((1 + p.1 * p.2ᵀ) * M.1).det ≠ 0 := by rw [h]; exact M'.2
      rw [Matrix.det_mul] at hd
      rw [← Matrix.det_one_add_mul_comm]
      exact left_ne_zero_of_mul hd

lemma Kk_Pk (M M' : InvMat n F) :
    Kk n k F M M' = Pk (k := k) M.1 M'.1 / (1 - ek n k F) := by
  rw [Kk_eq, count_eq]
  rfl

/-- extension by zero -/
noncomputable def ext0 (f : InvMat n F → ℝ) (A : Mt) : ℝ :=
  if h : A.det ≠ 0 then f ⟨A, h⟩ else 0

lemma ext0_val (f : InvMat n F → ℝ) (M : InvMat n F) : ext0 f M.1 = f M := dif_pos M.2

lemma ext_sum (f : InvMat n F → ℝ) (g : Mt → ℝ) :
    ∑ A, ext0 f A * g A = ∑ M : InvMat n F, f M * g M.1 := by
  calc ∑ A, ext0 f A * g A
      = ∑ A ∈ Finset.univ.filter (fun A : Mt => A.det ≠ 0), ext0 f A * g A := by
        refine (Finset.sum_filter_of_ne fun A _ hA => ?_).symm
        by_contra hd
        apply hA
        simp [ext0, hd]
    _ = ∑ M : {A : Mt // A.det ≠ 0}, ext0 f M.1 * g M.1 :=
        Finset.sum_subtype _ (by simp) _
    _ = ∑ M : InvMat n F, f M * g M.1 := by simp only [ext0_val]

lemma form_eq (f : InvMat n F → ℝ) :
    ∑ M, f M * applyK (Kk n k F) f M =
      (∑ A, ∑ B, ext0 f A * ext0 f B * Pk (k := k) A B) / (1 - ek n k F) := by
  have e : ∑ A : Mt, ∑ B : Mt, ext0 f A * ext0 f B * Pk (k := k) A B =
      ∑ M : InvMat n F, f M * ∑ M' : InvMat n F, f M' * Pk (k := k) M.1 M'.1 := by
    calc ∑ A : Mt, ∑ B : Mt, ext0 f A * ext0 f B * Pk (k := k) A B
        = ∑ A : Mt, ext0 f A * ∑ B : Mt, ext0 f B * Pk (k := k) A B := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun B _ => by ring
      _ = ∑ M : InvMat n F, f M * ∑ B : Mt, ext0 f B * Pk (k := k) M.1 B :=
          ext_sum f (fun A => ∑ B : Mt, ext0 f B * Pk (k := k) A B)
      _ = ∑ M : InvMat n F, f M * ∑ M' : InvMat n F, f M' * Pk (k := k) M.1 M'.1 := by
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [ext_sum f (fun B => Pk (k := k) M.1 B)]
  rw [e, Finset.sum_div]
  have e2 : ∀ M : InvMat n F, ∑ B : Mt, ext0 f B * Pk (k := k) M.1 B =
      ∑ M' : InvMat n F, f M' * Pk (k := k) M.1 M'.1 := fun M => ext_sum f _
  refine Finset.sum_congr rfl fun M _ => ?_
  unfold applyK
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun M' _ => ?_
  rw [Kk_Pk]
  ring

end ident
end LS45

open LinSysAmp in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsReversibleUnif (Kk n k F) ∧ IsPSDUnif (Kk n k F) ∧
      SecondEigLe (Kk n k F) (((Fintype.card F : ℝ) ^ k)⁻¹ / (1 - ek n k F)) ∧
      ((Fintype.card F : ℝ) ^ k)⁻¹ / (1 - ek n k F) < 4 * ((Fintype.card F : ℝ) ^ k)⁻¹ := by
  have hacc := lemma_4_5_accept (F := F) hk hkn
  have he : 0 < 1 - ek n k F := by linarith
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := LS45.card_F_pos
  have hP : (0 : ℝ) < ((Fintype.card F : ℝ) ^ k)⁻¹ := inv_pos.mpr (pow_pos hq _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M M'
    rw [LS45.Kk_Pk, LS45.Kk_Pk, LS45.Pk_symm]
  · intro f
    rw [LS45.form_eq]
    exact div_nonneg (LS45.Pk_psd _) he.le
  · intro f hf
    rw [LS45.form_eq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right he]
    have h0 : ∑ A, LS45.ext0 f A = 0 := by
      have := LS45.ext_sum f (fun _ => (1 : ℝ))
      simp only [mul_one] at this
      rw [this, hf]
    have h2 : ∑ A, LS45.ext0 f A ^ 2 = ∑ M, f M ^ 2 := by
      have := LS45.ext_sum f (LS45.ext0 f)
      simp only [LS45.ext0_val] at this
      simp only [sq]
      exact this
    rw [← h2]
    exact LS45.Pk_gap hk _ h0
  · rw [div_lt_iff₀ he]
    nlinarith
