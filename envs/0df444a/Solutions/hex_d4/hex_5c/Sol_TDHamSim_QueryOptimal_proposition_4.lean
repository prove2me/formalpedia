-- Prove2me | solution 1 for TDHamSim.QueryOptimal.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:37:59.253241+00:00
-- url     : https://prove2.me/submissions/b904c058-6eb7-4dbc-a16a-9947779642db

import Definitions.hex_f7.hex_9d.Def_TDHamSim_QueryOptimal_LCU
import Theorems.hex_5d.hex_3f.Thm_compiler_exact_circuit_synthesis
import Theorems.hex_eb.hex_21.Thm_TDHamSim_QueryOptimal_lemma_3

open scoped Matrix.Norms.L2Operator
open TDHamSim.QueryOptimal
open scoped Matrix

namespace P4W


/-- Inverse of `timeIndex`. -/
def tinv (m : ℕ) (j : Fin (2^m)) : Bits m := fun i => (QAlgorithms.bitsEquivFin m).symm j i.rev

lemma timeIndex_tinv (m : ℕ) (j : Fin (2^m)) : timeIndex m (tinv m j) = j := by
  unfold timeIndex tinv
  simp [Fin.rev_rev]

lemma tinv_timeIndex (m : ℕ) (t : Bits m) : tinv m (timeIndex m t) = t := by
  unfold timeIndex tinv
  funext i
  simp [Fin.rev_rev]

/-- Encoding of the abstract space into bit strings (inverse of `decode` on its range). -/
def enc (m a n : ℕ) : Space (2^m) a n → Bits (1+m+a+n)
  | Sum.inl v => fun i => if h : 1+m+a ≤ i.val then v ⟨i.val - (1+m+a), by have := i.isLt; omega⟩ else false
  | Sum.inr (j, u, v) => fun i =>
      if h0 : i.val = 0 then true
      else if h1 : i.val < 1+m then tinv m j ⟨i.val - 1, by have := i.isLt; omega⟩
      else if h2 : i.val < 1+m+a then u ⟨i.val - (1+m), by have := i.isLt; omega⟩
      else v ⟨i.val - (1+m+a), by have := i.isLt; omega⟩

lemma enc_inl_zero (m a n : ℕ) (v : Bits n) : enc m a n (Sum.inl v) ⟨0, by omega⟩ = false := by
  simp [enc]

lemma enc_inr_zero (m a n : ℕ) (p : Priv (2^m) a n) : enc m a n (Sum.inr p) ⟨0, by omega⟩ = true := by
  obtain ⟨j, u, v⟩ := p
  simp [enc]

lemma slice_t_inl (m a n : ℕ) (v : Bits n) :
    slice 1 m (by omega) (enc m a n (Sum.inl v)) = fun _ => false := by
  funext i
  simp only [slice, enc]
  rw [dif_neg (by omega)]

lemma slice_u_inl (m a n : ℕ) (v : Bits n) :
    slice (1+m) a (by omega) (enc m a n (Sum.inl v)) = fun _ => false := by
  funext i
  simp only [slice, enc]
  rw [dif_neg (by omega)]

lemma slice_v_inl (m a n : ℕ) (v : Bits n) :
    slice (1+m+a) n (by omega) (enc m a n (Sum.inl v)) = v := by
  funext i
  simp only [slice, enc]
  rw [dif_pos (by omega)]
  congr 1; ext; simp

lemma slice_t_inr (m a n : ℕ) (j : Fin (2^m)) (u : Bits a) (v : Bits n) :
    slice 1 m (by omega) (enc m a n (Sum.inr (j, u, v))) = tinv m j := by
  funext i
  simp only [slice, enc]
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr 1; ext; simp

lemma slice_u_inr (m a n : ℕ) (j : Fin (2^m)) (u : Bits a) (v : Bits n) :
    slice (1+m) a (by omega) (enc m a n (Sum.inr (j, u, v))) = u := by
  funext i
  simp only [slice, enc]
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr 1; ext; simp

lemma slice_v_inr (m a n : ℕ) (j : Fin (2^m)) (u : Bits a) (v : Bits n) :
    slice (1+m+a) n (by omega) (enc m a n (Sum.inr (j, u, v))) = v := by
  funext i
  simp only [slice, enc]
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  congr 1; ext; simp

lemma decode_enc (m a n : ℕ) (s : Space (2^m) a n) : decode m a n (enc m a n s) = some s := by
  rcases s with v | ⟨j, u, v⟩
  · simp only [decode]
    rw [enc_inl_zero, slice_t_inl, slice_u_inl, slice_v_inl]
    simp
  · simp only [decode]
    rw [enc_inr_zero, slice_t_inr, slice_u_inr, slice_v_inr, timeIndex_tinv]
    simp

lemma enc_injective (m a n : ℕ) : Function.Injective (enc m a n) := by
  intro s t h
  have := congrArg (decode m a n) h
  rw [decode_enc, decode_enc] at this
  exact Option.some_injective _ this


lemma enc_decode (m a n : ℕ) (x : Bits (1+m+a+n)) (s : Space (2^m) a n)
    (h : decode m a n x = some s) : enc m a n s = x := by
  simp only [decode] at h
  by_cases h0 : x ⟨0, by omega⟩ = true
  · rw [if_pos h0] at h
    cases h
    funext i
    simp only [enc]
    split_ifs with ha hb hc
    · have : i = ⟨0, by omega⟩ := Fin.ext ha
      rw [this, h0]
    · rw [tinv_timeIndex]; simp only [slice]; congr 1; ext; simp; omega
    · simp only [slice]; congr 1; ext; simp; omega
    · simp only [slice]; congr 1; ext; simp; omega
  · rw [if_neg h0] at h
    split_ifs at h with h1
    cases h
    funext i
    simp only [enc]
    split_ifs with ha
    · simp only [slice]; congr 1; ext; simp; omega
    · symm
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [this]; simpa using h0
      · by_cases hi1 : i.val < 1 + m
        · have := congrFun h1.1 ⟨i.val - 1, by omega⟩
          simp only [slice] at this
          convert this using 2; ext; simp; omega
        · have := congrFun h1.2 ⟨i.val - (1+m), by omega⟩
          simp only [slice] at this
          convert this using 2; ext; simp; omega

lemma decode_none_zero (m a n : ℕ) (x : Bits (1+m+a+n)) (h : decode m a n x = none) :
    x ⟨0, by omega⟩ = false := by
  simp only [decode] at h
  by_contra h0
  rw [if_pos (by simpa using h0)] at h
  cases h

abbrev Rest (m a n : ℕ) := {x : Bits (1+m+a+n) // decode m a n x = none}

def Fm (m a n : ℕ) : Space (2^m) a n ⊕ Rest m a n → Bits (1+m+a+n) :=
  Sum.elim (enc m a n) Subtype.val

lemma Fm_bij (m a n : ℕ) : Function.Bijective (Fm m a n) := by
  constructor
  · rintro (s | ⟨x, hx⟩) (t | ⟨y, hy⟩) h <;> simp only [Fm, Sum.elim_inl, Sum.elim_inr] at h
    · rw [enc_injective m a n h]
    · exfalso; have := decode_enc m a n s; rw [h, hy] at this; cases this
    · exfalso; have := decode_enc m a n t; rw [← h, hx] at this; cases this
    · subst h; rfl
  · intro x
    rcases hx : decode m a n x with _ | s
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inl s, enc_decode m a n x s hx⟩

noncomputable def Fe (m a n : ℕ) : (Space (2^m) a n ⊕ Rest m a n) ≃ Bits (1+m+a+n) :=
  Equiv.ofBijective (Fm m a n) (Fm_bij m a n)

lemma physical_F (m a n : ℕ) (U : Mat (Space (2^m) a n)) :
    (physical m a n U).submatrix (Fm m a n) (Fm m a n) =
      Matrix.fromBlocks U 0 0 (1 : Mat (Rest m a n)) := by
  ext s t
  rcases s with s | ⟨x, hx⟩ <;> rcases t with t | ⟨y, hy⟩
  · simp [Fm, physical, decode_enc]
  · simp [Fm, physical, decode_enc, hy]
  · simp [Fm, physical, decode_enc, hx]
  · show physical m a n U x y = _
    simp only [physical, hx, hy, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Subtype.ext_iff]

lemma sub_inj (m a n : ℕ) (M N : Mat (Bits (1+m+a+n)))
    (h : M.submatrix (Fm m a n) (Fm m a n) = N.submatrix (Fm m a n) (Fm m a n)) : M = N := by
  ext x y
  obtain ⟨s, rfl⟩ := (Fm_bij m a n).2 x
  obtain ⟨t, rfl⟩ := (Fm_bij m a n).2 y
  exact congrFun (congrFun h s) t

lemma physical_eq (m a n : ℕ) (U : Mat (Space (2^m) a n)) :
    physical m a n U = (Matrix.fromBlocks U 0 0 (1 : Mat (Rest m a n))).submatrix
      (Fe m a n).symm (Fe m a n).symm := by
  apply sub_inj
  rw [physical_F]
  ext s t
  simp only [Matrix.submatrix_apply]
  have : ∀ u, (Fe m a n).symm (Fm m a n u) = u := fun u => (Fe m a n).symm_apply_apply u
  rw [this, this]

lemma physical_mul (m a n : ℕ) (A B : Mat (Space (2^m) a n)) :
    physical m a n (A * B) = physical m a n A * physical m a n B := by
  rw [physical_eq, physical_eq, physical_eq, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma physical_conjTranspose (m a n : ℕ) (U : Mat (Space (2^m) a n)) :
    physical m a n Uᴴ = (physical m a n U)ᴴ := by
  rw [physical_eq, physical_eq, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
  simp

lemma physical_one (m a n : ℕ) : physical m a n (1 : Mat (Space (2^m) a n)) = 1 := by
  apply sub_inj
  rw [physical_F]
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.one_apply, (Fm_bij m a n).1.eq_iff]
  rcases s with s | s <;> rcases t with t | t <;> simp [Matrix.one_apply]

lemma physical_unitary (m a n : ℕ) (U : Mat (Space (2^m) a n)) (hU : Uᴴ * U = 1) :
    physical m a n U ∈ Matrix.unitaryGroup (Bits (1+m+a+n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [Matrix.star_eq_conjTranspose, ← physical_conjTranspose, ← physical_mul, hU, physical_one]

lemma physical_querySum (m a n : ℕ) (O : Fin (2^m) → Mat (Bits a × Bits n)) :
    physical m a n (querySum O) = controlledHAMT O := by
  apply sub_inj
  rw [physical_F]
  ext s t
  rcases s with (v | ⟨j, u, v⟩) | ⟨x, hx⟩ <;> rcases t with (v' | ⟨j', u', v'⟩) | ⟨y, hy⟩
  · simp only [Fm, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply, controlledHAMT, enc_inl_zero]
    simp [querySum, Matrix.one_apply, (enc_injective m a n).eq_iff]
  · simp only [Fm, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply, controlledHAMT, enc_inl_zero,
      enc_inr_zero]
    simp [querySum]
  · have hy0 := decode_none_zero m a n y hy
    have hne : enc m a n (Sum.inl v) ≠ y := by
      intro h; have := decode_enc m a n (Sum.inl v); rw [h, hy] at this; cases this
    simp only [Fm, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply, controlledHAMT, enc_inl_zero, hy0]
    simp [hne]
  · simp only [Fm, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply, controlledHAMT, enc_inl_zero,
      enc_inr_zero]
    simp [querySum]
  · simp only [Fm, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply, controlledHAMT, enc_inr_zero,
      slice_t_inr, slice_u_inr, slice_v_inr, timeIndex_tinv]
    simp [querySum]
  · have hy0 := decode_none_zero m a n y hy
    simp only [Fm, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply, controlledHAMT, enc_inr_zero, hy0]
    simp
  · have hx0 := decode_none_zero m a n x hx
    have hne : x ≠ enc m a n (Sum.inl v') := by
      intro h; have := decode_enc m a n (Sum.inl v'); rw [← h, hx] at this; cases this
    simp only [Fm, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply, controlledHAMT, enc_inl_zero, hx0]
    simp [hne]
  · have hx0 := decode_none_zero m a n x hx
    simp only [Fm, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply, controlledHAMT, enc_inr_zero, hx0]
    simp
  · have hx0 := decode_none_zero m a n x hx
    have hy0 := decode_none_zero m a n y hy
    simp only [Fm, Sum.elim_inl, Sum.elim_inr, Matrix.submatrix_apply, controlledHAMT, hx0, hy0,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Subtype.ext_iff]
    by_cases hxy : x = y <;> simp [hxy]



theorem act_mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (M : Matrix ι κ ℂ)
    (N : Matrix κ μ ℂ) (v : Ket μ) : act (M * N) v = act M (act N v) := by
  unfold act
  congr 1
  rw [← Matrix.mulVec_mulVec]

theorem act_add {ι κ : Type} [Fintype κ] (M N : Matrix ι κ ℂ) (v : Ket κ) :
    act (M + N) v = act M v + act N v := by
  unfold act
  ext i
  simp [Matrix.add_mulVec]

theorem act_smul {ι κ : Type} [Fintype κ] (c : ℂ) (M : Matrix ι κ ℂ) (v : Ket κ) :
    act (c • M) v = c • act M v := by
  unfold act
  ext i
  simp [Matrix.smul_mulVec]

theorem act_one {ι : Type} [Fintype ι] [DecidableEq ι] (v : Ket ι) : act (1 : Mat ι) v = v := by
  unfold act
  ext i
  simp

theorem iota_adj_mul {a n : ℕ} : (iota a n)ᴴ * iota a n = (1 : Mat (Bits n)) := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, iota, Matrix.one_apply]
  rw [Finset.sum_eq_single ((fun _ => false), x)]
  · by_cases h : x = y <;> simp [h]
  · intro b _ hb
    by_cases h : b.1 = (fun _ => false) ∧ b.2 = x
    · exfalso; apply hb; ext <;> simp [h.1, h.2]
    · simp [h]
  · simp

theorem anc_eq {a n : ℕ} : ancProj a n = iota a n * (iota a n)ᴴ := rfl

theorem anc_herm {a n : ℕ} : (ancProj a n)ᴴ = ancProj a n := by
  rw [anc_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem anc_idem {a n : ℕ} : ancProj a n * ancProj a n = ancProj a n := by
  rw [anc_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (iota a n)ᴴ, iota_adj_mul, Matrix.one_mul]

theorem iota_adj_anc {a n : ℕ} : (iota a n)ᴴ * ancProj a n = (iota a n)ᴴ := by
  rw [anc_eq, ← Matrix.mul_assoc, iota_adj_mul, Matrix.one_mul]

theorem anc_iota {a n : ℕ} : ancProj a n * iota a n = iota a n := by
  rw [anc_eq, Matrix.mul_assoc, iota_adj_mul, Matrix.mul_one]

theorem cs_sq (w : ℝ) (hw : 0 ≤ w) : cosine w ^ 2 + sine w ^ 2 = 1 := by
  unfold cosine sine
  rw [div_pow, div_pow, Real.sq_sqrt (by linarith)]
  have : (1 + w / 2) ≠ 0 := by positivity
  field_simp
  ring

theorem localR_unitary (a n : ℕ) (w : ℝ) (hw : 0 ≤ w) : IsUnitary (localR a n w) := by
  have h := cs_sq w hw
  have hC : ((cosine w : ℝ) : ℂ) ^ 2 + ((sine w : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have hι := iota_adj_mul (a := a) (n := n)
  have hP := anc_idem (a := a) (n := n)
  have hιP := iota_adj_anc (a := a) (n := n)
  have hPι := anc_iota (a := a) (n := n)
  have hPh := anc_herm (a := a) (n := n)
  unfold IsUnitary localR
  constructor
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sub, hPh, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_assoc, hι, hP, hιP, hPι, smul_smul]
    simp only [Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I, map_mul, ← anc_eq]
    refine Matrix.fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (norm := module) hC • (1 : Mat (Bits n))
    · module
    · module
    · have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (norm := module) hC • ((-(Complex.I ^ 2)) • ancProj a n) + hI • (-(1 : Mat (Bits a × Bits n)))
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sub, hPh, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_assoc, hι, hP, hιP, hPι, smul_smul]
    simp only [Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I, map_mul, ← anc_eq]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    refine Matrix.fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (norm := module) hC • (1 : Mat (Bits n)) + hI • (-(((sine w : ℂ)) ^ 2) • (1 : Mat (Bits n)))
    · linear_combination (norm := module) hI • (((sine w : ℂ) * (cosine w : ℂ)) • (iota a n)ᴴ)
    · linear_combination (norm := module) hI • (((sine w : ℂ) * (cosine w : ℂ)) • iota a n)
    · linear_combination (norm := module) hC • ancProj a n +
        hI • (-(((cosine w : ℂ) ^ 2) • ancProj a n + 1 - ancProj a n))

/-! Reindexing of one update step. -/

abbrev LSp (J a n : ℕ) (j : Fin J) :=
  Sum (Sum (Bits n) (Bits a × Bits n)) ({i : Fin J // i ≠ j} × (Bits a × Bits n))

def Hj (J a n : ℕ) (j : Fin J) : LSp J a n j → Space J a n
  | Sum.inl (Sum.inl x) => Sum.inl x
  | Sum.inl (Sum.inr z) => Sum.inr (j, z)
  | Sum.inr (i, z) => Sum.inr (i.val, z)

lemma Hj_bij (J a n : ℕ) (j : Fin J) : Function.Bijective (Hj J a n j) := by
  constructor
  · rintro ((x | z) | ⟨⟨i, hi⟩, z⟩) ((y | z') | ⟨⟨i', hi'⟩, z'⟩) h <;>
      simp_all [Hj] <;> exact absurd h.1.symm hi'
  · rintro (x | ⟨i, z⟩)
    · exact ⟨Sum.inl (Sum.inl x), rfl⟩
    · by_cases hi : i = j
      · subst hi; exact ⟨Sum.inl (Sum.inr z), rfl⟩
      · exact ⟨Sum.inr (⟨i, hi⟩, z), rfl⟩

lemma upd_sub (J a n : ℕ) (w : ℝ) (j : Fin J) :
    (update J a n w j).submatrix (Hj J a n j) (Hj J a n j) =
      Matrix.fromBlocks (localR a n w) 0 0 1 := by
  ext u t
  rcases u with (x | z) | ⟨⟨i, hi⟩, z⟩ <;> rcases t with (y | z') | ⟨⟨i', hi'⟩, z'⟩
  · simp [Hj, update, localR, Matrix.one_apply]
  · simp [Hj, update, localR]
  · simp [Hj, update, hi']
  · simp [Hj, update, localR]
  · simp [Hj, update, localR]
  · simp [Hj, update, Ne.symm hi']
  · simp [Hj, update, hi]
  · simp [Hj, update, hi]
  · simp only [Hj, update, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
      Prod.mk.injEq, Subtype.mk.injEq, hi, if_false]
    by_cases h1 : i = i' <;> by_cases h2 : z = z' <;> simp [h1, h2]


lemma update_eq (J a n : ℕ) (w : ℝ) (j : Fin J) :
    update J a n w j = (Matrix.fromBlocks (localR a n w) 0 0 1).submatrix
      (Equiv.ofBijective _ (Hj_bij J a n j)).symm (Equiv.ofBijective _ (Hj_bij J a n j)).symm := by
  rw [← upd_sub]
  ext x y
  simp only [Matrix.submatrix_apply, Equiv.ofBijective_apply_symm_apply]

lemma update_unitary (J a n : ℕ) (w : ℝ) (hw : 0 ≤ w) (j : Fin J) :
    (update J a n w j)ᴴ * update J a n w j = 1 := by
  rw [update_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have hL := (localR_unitary a n w hw).1
  simp only [hL, Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_one]
  rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

lemma foldl_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (l : List (Mat ι)) :
    ∀ acc : Mat ι, (∀ R ∈ l, Rᴴ * R = 1) → accᴴ * acc = 1 →
      (l.foldl (fun acc R => R * acc) acc)ᴴ * (l.foldl (fun acc R => R * acc) acc) = 1 := by
  induction l with
  | nil => intro acc _ h; simpa using h
  | cons R l ih =>
    intro acc hl hacc
    simp only [List.foldl_cons]
    apply ih
    · intro R' hR'; exact hl R' (List.mem_cons_of_mem _ hR')
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ, hl R List.mem_cons_self,
        Matrix.one_mul, hacc]

lemma updates_unitary (J a n : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    (updates J a n w)ᴴ * updates J a n w = 1 := by
  unfold updates
  apply foldl_unitary
  · intro R hR
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hR
    exact update_unitary J a n w hw j
  · simp

noncomputable def blk {J a n : ℕ} (j : Fin J) (g : Ket (Priv J a n)) : Ket (Bits a × Bits n) :=
  WithLp.toLp 2 (fun z => g (j, z))

lemma mulVec_Hj (J a n : ℕ) (w : ℝ) (j : Fin J) (v : Space J a n → ℂ) (u : LSp J a n j) :
    (update J a n w j *ᵥ v) (Hj J a n j u) =
      (Matrix.fromBlocks (localR a n w) 0 0 1 *ᵥ (v ∘ Hj J a n j)) u := by
  rw [← upd_sub]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp]
  exact ((Equiv.ofBijective _ (Hj_bij J a n j)).sum_comp
    (fun s => update J a n w j (Hj J a n j u) s * v s)).symm

lemma comp_Hj (J a n : ℕ) (j : Fin J) (p : Ket (Bits n)) (g : Ket (Priv J a n)) :
    (fun s => (join p g) s) ∘ Hj J a n j =
      Sum.elim (fun x => (join p (blk j g)) x) (fun r => g (r.1.val, r.2)) := by
  funext u
  rcases u with (x | z) | ⟨⟨i, hi⟩, z⟩ <;> rfl

lemma act_update (J a n : ℕ) (w : ℝ) (j : Fin J) (p : Ket (Bits n)) (g : Ket (Priv J a n)) :
    act (update J a n w j) (join p g) =
      join (WithLp.toLp 2 (fun x => act (localR a n w) (join p (blk j g)) (Sum.inl x)))
        (WithLp.toLp 2 (fun q => if q.1 = j then act (localR a n w) (join p (blk j g)) (Sum.inr q.2)
          else g q)) := by
  ext s
  obtain ⟨u, rfl⟩ := (Hj_bij J a n j).2 s
  have key := mulVec_Hj J a n w j (fun s => (join p g) s) u
  rw [comp_Hj, Matrix.fromBlocks_mulVec] at key
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.one_mulVec] at key
  rcases u with (x | z) | ⟨⟨i, hi⟩, z⟩
  · exact key
  · simp only [join, act, Hj] at key ⊢
    simpa using key
  · simp only [join, act, Hj] at key ⊢
    simpa [hi] using key



def wsub (d : ℕ) : (Wires d 0 → Bool) → Bits d := fun x i => x (Sum.inl i)

def wE (d : ℕ) : (Wires d 0 → Bool) ≃ Bits d where
  toFun := wsub d
  invFun y := Sum.elim y (fun i => i.elim0)
  left_inv x := by
    funext v
    rcases v with v | v
    · rfl
    · exact v.elim0
  right_inv y := rfl

lemma wsub_bij (d : ℕ) : Function.Bijective (wsub d) := (wE d).bijective

lemma sub_unitary {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix β β ℂ) (hM : M ∈ Matrix.unitaryGroup β ℂ) (e : α → β) (he : Function.Bijective e) :
    M.submatrix e e ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM ⊢
  rw [Matrix.star_eq_conjTranspose] at hM ⊢
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ e e e he, hM]
  ext a b
  simp [Matrix.one_apply, he.1.eq_iff]

lemma gate_translate {d : ℕ} (g : QAlgorithms.GateApp QuantumLTF.Membership.gates12 d) :
    ∃ G : ConstDepthUnitary.Gate (Wires d 0), G.IsStandard ∧
      G.matrix = (QAlgorithms.embedOp g.gate.mat g.wires).submatrix (wsub d) (wsub d) := by
  obtain ⟨⟨k, M⟩, ⟨hU, h1, h2⟩, wires⟩ := g
  simp only at hU h1 h2 wires ⊢
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · let e : Bool → QAlgorithms.Qubits 1 := fun b _ => b
    have he : Function.Bijective e := by
      constructor
      · intro b c h; exact congrFun h 0
      · intro y; exact ⟨y 0, by funext i; rw [Fin.fin_one_eq_zero i]⟩
    have hu : M.submatrix e e ∈ Matrix.unitaryGroup Bool ℂ := sub_unitary M hU e he
    refine ⟨ConstDepthUnitary.Gate.one (Sum.inl (wires 0)) ⟨M.submatrix e e, hu⟩, trivial, ?_⟩
    ext x y
    simp only [ConstDepthUnitary.Gate.matrix, QAlgorithms.embedOp, Matrix.of_apply,
      Matrix.submatrix_apply]
    have hcond : (∀ v : Wires d 0, v ≠ Sum.inl (wires 0) → x v = y v) ↔
        (∀ a : Fin d, a ∉ Set.range wires → wsub d x a = wsub d y a) := by
      constructor
      · intro h a ha; apply h; intro hv; apply ha; exact ⟨0, (Sum.inl_injective hv).symm⟩
      · intro h v hv
        rcases v with a | a
        · apply h; rintro ⟨i, rfl⟩; apply hv; rw [Fin.fin_one_eq_zero i]
        · exact a.elim0
    have hx : wsub d x ∘ wires = e (x (Sum.inl (wires 0))) := by
      funext i; simp [e, wsub, Fin.fin_one_eq_zero i]
    have hy : wsub d y ∘ wires = e (y (Sum.inl (wires 0))) := by
      funext i; simp [e, wsub, Fin.fin_one_eq_zero i]
    rw [hx, hy]
    by_cases hc : ∀ v : Wires d 0, v ≠ Sum.inl (wires 0) → x v = y v
    · rw [if_pos hc, if_pos (hcond.1 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hcond.2 h))]
  · let e : Bool × Bool → QAlgorithms.Qubits 2 := fun p i => if i = 0 then p.1 else p.2
    have he : Function.Bijective e := by
      constructor
      · rintro ⟨b1, b2⟩ ⟨c1, c2⟩ h
        have h0 := congrFun h 0
        have h1' := congrFun h 1
        simp [e] at h0 h1'
        rw [h0, h1']
      · intro y
        refine ⟨(y 0, y 1), ?_⟩
        funext i; fin_cases i <;> simp [e]
    have hu : M.submatrix e e ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := sub_unitary M hU e he
    have hne : (Sum.inl (wires 0) : Wires d 0) ≠ Sum.inl (wires 1) := by
      intro h; have := wires.injective (Sum.inl_injective h); exact absurd this (by decide)
    refine ⟨ConstDepthUnitary.Gate.two (Sum.inl (wires 0)) (Sum.inl (wires 1)) hne
      ⟨M.submatrix e e, hu⟩, trivial, ?_⟩
    ext x y
    simp only [ConstDepthUnitary.Gate.matrix, QAlgorithms.embedOp, Matrix.of_apply,
      Matrix.submatrix_apply]
    have hcond : (∀ v : Wires d 0, v ≠ Sum.inl (wires 0) → v ≠ Sum.inl (wires 1) → x v = y v) ↔
        (∀ a : Fin d, a ∉ Set.range wires → wsub d x a = wsub d y a) := by
      constructor
      · intro h a ha
        apply h
        · intro hv; apply ha; exact ⟨0, (Sum.inl_injective hv).symm⟩
        · intro hv; apply ha; exact ⟨1, (Sum.inl_injective hv).symm⟩
      · intro h v hv1 hv2
        rcases v with a | a
        · apply h; rintro ⟨i, rfl⟩
          fin_cases i
          · exact hv1 rfl
          · exact hv2 rfl
        · exact a.elim0
    have hx : wsub d x ∘ wires = e (x (Sum.inl (wires 0)), x (Sum.inl (wires 1))) := by
      funext i; fin_cases i <;> simp [e, wsub]
    have hy : wsub d y ∘ wires = e (y (Sum.inl (wires 0)), y (Sum.inl (wires 1))) := by
      funext i; fin_cases i <;> simp [e, wsub]
    rw [hx, hy]
    by_cases hc : ∀ v : Wires d 0, v ≠ Sum.inl (wires 0) → v ≠ Sum.inl (wires 1) → x v = y v
    · rw [if_pos hc, if_pos (hcond.1 hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hcond.2 h))]


lemma one_sub (d : ℕ) : (1 : Mat (Bits d)).submatrix (wsub d) (wsub d) = 1 := by
  ext x y
  simp [Matrix.one_apply, (wsub_bij d).1.eq_iff]

lemma circ_translate {d t : ℕ} (c : QAlgorithms.Circuit QuantumLTF.Membership.gates12 d) :
    ∃ L : ConstDepthUnitary.OCircuit (Wires d 0) t,
      (∀ l ∈ L, ∀ g ∈ l.gates, g.IsStandard ∧ g.queryCount = 0) ∧
      ∀ O, ConstDepthUnitary.OCircuit.matrix O L = c.unitary.submatrix (wsub d) (wsub d) := by
  induction c with
  | nil =>
    refine ⟨[], by simp, fun O => ?_⟩
    simp only [ConstDepthUnitary.OCircuit.matrix, QAlgorithms.Circuit.unitary, List.map_nil,
      List.reverse_nil, List.prod_nil]
    exact (one_sub d).symm
  | cons g c ih =>
    obtain ⟨L, hL, hM⟩ := ih
    obtain ⟨G, hG, hGm⟩ := gate_translate g
    refine ⟨⟨[ConstDepthUnitary.OGate.gate G], List.pairwise_singleton _ _⟩ :: L, ?_, fun O => ?_⟩
    · intro l hl g' hg'
      rcases List.mem_cons.1 hl with rfl | hl
      · simp only [List.mem_singleton] at hg'
        subst hg'
        exact ⟨hG, rfl⟩
      · exact hL l hl g' hg'
    · simp only [ConstDepthUnitary.OCircuit.matrix, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, Matrix.mul_one, hM O, ConstDepthUnitary.OGate.matrix, hGm]
      rw [← Matrix.submatrix_mul _ _ _ _ _ (wsub_bij d)]
      congr 1
      simp [QAlgorithms.Circuit.unitary, List.prod_append]

def qLayer (d : ℕ) : ConstDepthUnitary.OLayer (Wires d 0) d :=
  ⟨[ConstDepthUnitary.OGate.query Function.Embedding.inl], List.pairwise_singleton _ _⟩

lemma qLayer_matrix (d : ℕ) (O : Mat (Bits d)) :
    ((qLayer d).gates.map (ConstDepthUnitary.OGate.matrix O)).prod = O.submatrix (wsub d) (wsub d) := by
  simp only [qLayer, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  ext x y
  simp only [ConstDepthUnitary.OGate.matrix, Matrix.of_apply, Matrix.submatrix_apply]
  rw [if_pos]
  · rfl
  · intro v hv
    rcases v with v | v
    · exact absurd rfl (hv v)
    · exact v.elim0

lemma act_sub_wireZero (d : ℕ) (M : Mat (Bits d)) (v : Ket (Bits d)) :
    act (M.submatrix (wsub d) (wsub d)) (wireZero d 0 v) = wireZero d 0 (act M v) := by
  have hz : ∀ (u : Ket (Bits d)) (x : Wires d 0 → Bool), (wireZero d 0 u) x = u (wsub d x) := by
    intro u x
    simp only [wireZero]
    rw [if_pos (funext fun i => i.elim0)]
    rfl
  ext x
  rw [hz]
  show (M.submatrix (wsub d) (wsub d) *ᵥ (wireZero d 0 v)) x = (M *ᵥ v) (wsub d x)
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  apply Fintype.sum_equiv (wE d)
  intro y
  rw [hz]
  rfl

lemma circuit_exists (d : ℕ) (hd : 1 ≤ d) (V : Mat (Bits d))
    (hV : V ∈ Matrix.unitaryGroup (Bits d) ℂ) :
    ∃ c : ConstDepthUnitary.OCircuit (Wires d 0) d, c.IsStandard ∧ c.queries = 1 ∧
      ∀ O : Mat (Bits d), Implements c O (V * O) := by
  obtain ⟨cc, hcc⟩ := compiler_exact_circuit_synthesis d hd V hV
  obtain ⟨L, hL, hM⟩ := circ_translate (t := d) cc
  refine ⟨qLayer d :: L, ?_, ?_, ?_⟩
  · intro l hl g hg
    rcases List.mem_cons.1 hl with rfl | hl
    · simp only [qLayer, List.mem_singleton] at hg
      subst hg; trivial
    · exact (hL l hl g hg).1
  · simp only [ConstDepthUnitary.OCircuit.queries, List.map_cons, List.sum_cons]
    have h0 : (L.map fun l => (l.gates.map ConstDepthUnitary.OGate.queryCount).sum).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
      exact (hL l hl g hg).2
    rw [h0]
    simp [qLayer, ConstDepthUnitary.OGate.queryCount]
  · intro O v
    simp only [ConstDepthUnitary.OCircuit.matrix, hM O, qLayer_matrix, hcc]
    rw [← Matrix.submatrix_mul _ _ _ _ _ (wsub_bij d), act_sub_wireZero]



theorem conj_diag_inv {ι : Type} [Fintype ι] [DecidableEq ι] (U : Mat ι) (hU1 : U * Uᴴ = 1)
    (hU2 : Uᴴ * U = 1) (d : ι → ℂ) (hd : ∀ i, d i ≠ 0) :
    (U * Matrix.diagonal d * Uᴴ)⁻¹ = U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᴴ := by
  apply Matrix.inv_eq_right_inv
  calc U * Matrix.diagonal d * Uᴴ * (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᴴ)
      = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal (fun i => (d i)⁻¹) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hU2, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
      have : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℂ) := by
        funext i; exact mul_inv_cancel₀ (hd i)
      rw [this]
      simp [hU1]

theorem shift_mul_inv {ι : Type} [Fintype ι] [DecidableEq ι] (K : Mat ι) (hK : K.IsHermitian) (x : ℝ) :
    (1 + (Complex.I * (x : ℂ)) • K) * (1 + (Complex.I * (x : ℂ)) • K)⁻¹ = 1 := by
  classical
  set Uu : Mat ι := (hK.eigenvectorUnitary : Matrix ι ι ℂ) with hUu
  have hU1 : Uu * Uuᴴ = 1 := by
    have := Unitary.coe_mul_star_self hK.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  have hU2 : Uuᴴ * Uu = 1 := by
    have := Unitary.coe_star_mul_self hK.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  set ev : ι → ℝ := hK.eigenvalues with hev
  have hspec : K = Uu * Matrix.diagonal (fun i => (ev i : ℂ)) * Uuᴴ := by
    have := hK.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  set c : ℂ := Complex.I * (x : ℂ) with hc
  have hdiag_conj : c • K = Uu * Matrix.diagonal (fun i => c * (ev i : ℂ)) * Uuᴴ := by
    conv_lhs => rw [hspec]
    have : Matrix.diagonal (fun i => c * (ev i : ℂ)) = c • Matrix.diagonal (fun i => (ev i : ℂ)) := by
      rw [← Matrix.diagonal_smul]; rfl
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have hone : (1 : Mat ι) = Uu * Matrix.diagonal (fun _ => (1 : ℂ)) * Uuᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
  have hsum : ∀ a b : ι → ℂ, Uu * Matrix.diagonal a * Uuᴴ + Uu * Matrix.diagonal b * Uuᴴ =
      Uu * Matrix.diagonal (fun i => a i + b i) * Uuᴴ := by
    intro a b
    rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  have hA : 1 + c • K = Uu * Matrix.diagonal (fun i => 1 + c * (ev i : ℂ)) * Uuᴴ := by
    rw [hdiag_conj, hone, hsum]
  have hne : ∀ i, (1 + c * (ev i : ℂ)) ≠ 0 := by
    have hx : ∀ x y : ℝ, (1 + Complex.I * (x : ℂ) * (y : ℂ)) ≠ 0 := by
      intro x y h
      have := congrArg Complex.re h
      simp at this
    intro i
    exact hx _ _
  rw [hA, conj_diag_inv Uu hU1 hU2 _ hne]
  calc Uu * Matrix.diagonal (fun i => 1 + c * (ev i : ℂ)) * Uuᴴ *
        (Uu * Matrix.diagonal (fun i => (1 + c * (ev i : ℂ))⁻¹) * Uuᴴ)
      = Uu * Matrix.diagonal (fun i => (1 + c * (ev i : ℂ)) * (1 + c * (ev i : ℂ))⁻¹) * Uuᴴ := by
        calc _ = Uu * Matrix.diagonal (fun i => 1 + c * (ev i : ℂ)) * (Uuᴴ * Uu) *
              Matrix.diagonal (fun i => (1 + c * (ev i : ℂ))⁻¹) * Uuᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
            rw [hU2, Matrix.mul_one, Matrix.mul_assoc Uu, Matrix.diagonal_mul_diagonal]
    _ = 1 := by
      have : (fun i => (1 + c * (ev i : ℂ)) * (1 + c * (ev i : ℂ))⁻¹) = fun _ => (1 : ℂ) := by
        funext i; exact mul_inv_cancel₀ (hne i)
      rw [this]; simp [hU1]

/-! Norm identities. -/

lemma nsq_eq {ι : Type} [Fintype ι] (x : Ket ι) :
    ‖x‖ ^ 2 = (∑ i, star (x i) * x i).re := by
  rw [EuclideanSpace.norm_sq_eq, Complex.re_sum]
  congr 1
  funext i
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma nsq_act {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℂ) (y : Ket κ) :
    ‖act X y‖ ^ 2 = (∑ i, star (y i) * ((Xᴴ * X) *ᵥ (fun k => y k)) i).re := by
  rw [nsq_eq]
  congr 1
  have h1 : (∑ i, star ((act X y) i) * (act X y) i) =
      star (X *ᵥ (fun k => y k)) ⬝ᵥ (X *ᵥ (fun k => y k)) := rfl
  have h2 : (∑ i, star (y i) * ((Xᴴ * X) *ᵥ (fun k => y k)) i) =
      star (fun k => y k) ⬝ᵥ ((Xᴴ * X) *ᵥ (fun k => y k)) := rfl
  rw [h1, h2, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

lemma nsq_act_of_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℂ)
    (c : ℝ) (hX : Xᴴ * X = (c : ℂ) • (1 : Mat κ)) (y : Ket κ) :
    ‖act X y‖ ^ 2 = c * ‖y‖ ^ 2 := by
  rw [nsq_act, hX, nsq_eq]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ i, star (y i) * ((c : ℂ) * y i)) = (c : ℂ) * ∑ i, star (y i) * y i by
    rw [Finset.mul_sum]; congr 1; funext i; ring]
  rw [Complex.re_ofReal_mul]

lemma nsq_join {ι κ : Type} [Fintype ι] [Fintype κ] (p : Ket ι) (q : Ket κ) :
    ‖join p q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  rw [nsq_eq, nsq_eq, nsq_eq, Fintype.sum_sum_type, Complex.add_re]
  rfl

lemma opNorm_le_of {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ v : Ket κ, ‖act A v‖ ≤ C * ‖v‖) : ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  exact h v


lemma midpoint_bound {n : ℕ} (α w : ℝ) (K : Mat (Bits n)) (hK : K.IsHermitian) (u : Ket (Bits n)) :
    ‖act (midpoint α w K) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  set κ : ℝ := w / (2 * α) with hκ
  have hinv : (1 + (Complex.I * (κ : ℂ)) • K) * midpoint α w K = 1 := shift_mul_inv K hK κ
  set y := act (midpoint α w K) u with hy
  have hu : u = act (1 + (Complex.I * (κ : ℂ)) • K) y := by
    rw [hy, ← act_mul, hinv, act_one]
  have hXX : (1 + (Complex.I * (κ : ℂ)) • K)ᴴ * (1 + (Complex.I * (κ : ℂ)) • K) =
      1 + ((κ : ℂ) ^ 2) • (Kᴴ * K) := by
    have hKe : Kᴴ = K := hK
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hKe]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (norm := module) hI • ((-(κ : ℂ) ^ 2) • (K * K))
  have hK2 := nsq_act K y
  have goal : ‖u‖ ^ 2 = ‖y‖ ^ 2 + κ ^ 2 * ‖act K y‖ ^ 2 := by
    conv_lhs => rw [hu]
    rw [nsq_act, hXX]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, Complex.add_re]
    have e1 : (∑ i, star (y i) * y i).re = ‖y‖ ^ 2 := (nsq_eq y).symm
    have e2 : (∑ i, star (y i) * ((κ : ℂ) ^ 2 * ((Kᴴ * K) *ᵥ (fun k => y k)) i)).re =
        κ ^ 2 * ‖act K y‖ ^ 2 := by
      rw [hK2]
      rw [show (∑ i, star (y i) * ((κ : ℂ) ^ 2 * ((Kᴴ * K) *ᵥ (fun k => y k)) i)) =
        ((κ ^ 2 : ℝ) : ℂ) * ∑ i, star (y i) * ((Kᴴ * K) *ᵥ (fun k => y k)) i by
        rw [Finset.mul_sum]; congr 1; funext i; push_cast; ring]
      rw [Complex.re_ofReal_mul]
    have e1' : (∑ i, star (y i) * (fun k => y k) i).re = ‖y‖ ^ 2 := e1
    rw [e1', e2]
  show ‖y‖ ^ 2 ≤ ‖u‖ ^ 2
  rw [goal]
  nlinarith [sq_nonneg κ, sq_nonneg ‖act K y‖]

lemma catalyst_bound {n a : ℕ} (α w : ℝ) (hw : 0 ≤ w) (K : Mat (Bits n)) (hK : K.IsHermitian)
    (O : Mat (Bits a × Bits n)) (hO : O.IsHermitian) (hOU : IsUnitary O) (u : Ket (Bits n)) :
    ‖act (catalyst α w K O) u‖ ^ 2 ≤ w * ‖u‖ ^ 2 := by
  have hOe : Oᴴ = O := hO
  have hOO : O * O = 1 := by have := hOU.1; rwa [hOe] at this
  have h1 : (1 + Complex.I • O)ᴴ * (1 + Complex.I • O) = (2:ℂ) • (1 : Mat (Bits a × Bits n)) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hOe]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hOO, Complex.star_def, Complex.conj_I]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (norm := module) hI • (-(1 : Mat (Bits a × Bits n)))
  have h2 : ((1 + Complex.I • O) * iota a n)ᴴ * ((1 + Complex.I • O) * iota a n) =
      (2:ℂ) • (1 : Mat (Bits n)) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + Complex.I • O)ᴴ, h1,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, iota_adj_mul]
  have hZ : ((Real.sqrt (w/2) : ℂ) • ((1 + Complex.I • O) * iota a n))ᴴ *
      ((Real.sqrt (w/2) : ℂ) • ((1 + Complex.I • O) * iota a n)) = ((w:ℝ):ℂ) • (1 : Mat (Bits n)) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal]
    have : Real.sqrt (w/2) * Real.sqrt (w/2) = w/2 := Real.mul_self_sqrt (by linarith)
    rw [← Complex.ofReal_mul, this]
    push_cast; ring
  have hcat : catalyst α w K O =
      ((Real.sqrt (w/2) : ℂ) • ((1 + Complex.I • O) * iota a n)) * midpoint α w K := by
    unfold catalyst; rw [Matrix.smul_mul]
  rw [hcat, act_mul, nsq_act_of_eq _ w hZ]
  exact mul_le_mul_of_nonneg_left (midpoint_bound α w K hK u) hw

lemma cayley_iso {n a : ℕ} (K : Mat (Bits n)) (O : Mat (Bits a × Bits n))
    (α w : ℝ) (hα : 0 < α) (hw : 0 < w) (hw1 : w ≤ 1)
    (hK : K.IsHermitian) (hbound : opNorm K ≤ α)
    (hO : O.IsHermitian) (hOU : IsUnitary O)
    (hblock : ∀ x y, O ((fun _ => false), x) ((fun _ => false), y) = (α : ℂ)⁻¹*K x y)
    (u : Ket (Bits n)) : ‖act (cayley α w K) u‖ ^ 2 = ‖u‖ ^ 2 := by
  obtain ⟨hR, hid⟩ := lemma_3 K O α w hα hw hw1 hK hbound hO hOU hblock
  have e := congrArg (fun x => ‖x‖ ^ 2) (hid u)
  rw [nsq_act_of_eq _ 1 (by simpa using hR.1), nsq_join, nsq_join,
    nsq_act_of_eq O 1 (by simpa using hOU.1)] at e
  linarith

lemma cayleyPrefix_succ {n : ℕ} (H : ℝ → Mat (Bits n)) (α T : ℝ) (J k : ℕ) :
    cayleyPrefix H α T J (k+1) =
      cayley α (stepWeight α T J) (H (grid J T k)) * cayleyPrefix H α T J k := by
  simp only [cayleyPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma cayleyPrefix_zero {n : ℕ} (H : ℝ → Mat (Bits n)) (α T : ℝ) (J : ℕ) :
    cayleyPrefix H α T J 0 = 1 := by
  simp [cayleyPrefix]

lemma grid_mem (J : ℕ) (hJ : 0 < J) (T : ℝ) (hT : 0 < T) (k : ℕ) (hk : k ≤ J) :
    grid J T k ∈ Set.Icc 0 T := by
  unfold grid
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hk' : (k:ℝ) ≤ J := by exact_mod_cast hk
  constructor
  · positivity
  · rw [div_le_iff₀ hJ']; nlinarith



theorem act_fromBlocks {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Mat ι) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Mat κ) (x : Ket ι) (y : Ket κ) :
    act (Matrix.fromBlocks A B C D) (join x y) =
      join (act A x + act B y) (act C x + act D y) := by
  unfold act join
  ext i
  rcases i with i | i
  · simp [Matrix.fromBlocks_mulVec]
  · simp [Matrix.fromBlocks_mulVec]

lemma act_querySum {J a n : ℕ} (O : Fin J → Mat (Bits a × Bits n)) (v : Ket (Bits n))
    (g : Ket (Priv J a n)) :
    act (querySum O) (join v g) = join v (act (hamT O) g) := by
  unfold querySum
  rw [act_fromBlocks]
  congr 1
  · ext i; simp [act]
  · ext i; simp [act]

lemma act_hamT {J a n : ℕ} (O : Fin J → Mat (Bits a × Bits n)) (g : Ket (Priv J a n)) :
    act (hamT O) g =
      WithLp.toLp 2 (fun q => (act (O q.1) (WithLp.toLp 2 (fun z => g (q.1, z)))) q.2) := by
  ext q
  show (hamT O *ᵥ (fun k => g k)) q = (O q.1 *ᵥ (fun z => g (q.1, z))) q.2
  simp only [Matrix.mulVec, dotProduct, hamT, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single q.1]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

noncomputable def cvec {J a n : ℕ} (H : ℝ → Mat (Bits n)) (α T : ℝ)
    (O : Fin J → Mat (Bits a × Bits n)) (v : Ket (Bits n)) (i : Fin J) : Ket (Bits a × Bits n) :=
  act (catalyst α (stepWeight α T J) (H (grid J T i)) (O i)) (act (cayleyPrefix H α T J i) v)

noncomputable def g0 {J a n : ℕ} (H : ℝ → Mat (Bits n)) (α T : ℝ)
    (O : Fin J → Mat (Bits a × Bits n)) (v : Ket (Bits n)) : Ket (Priv J a n) :=
  WithLp.toLp 2 (fun q => (act (O q.1) (cvec H α T O v q.1)) q.2)

noncomputable def hvec {J a n : ℕ} (H : ℝ → Mat (Bits n)) (α T : ℝ)
    (O : Fin J → Mat (Bits a × Bits n)) (v : Ket (Bits n)) (k : ℕ) : Ket (Priv J a n) :=
  WithLp.toLp 2 (fun q => if q.1.val < k then (cvec H α T O v q.1) q.2 else (g0 H α T O v) q)

lemma act_gamma {J a n : ℕ} (H : ℝ → Mat (Bits n)) (α T : ℝ)
    (O : Fin J → Mat (Bits a × Bits n)) (v : Ket (Bits n)) :
    act (gamma H α T O) v = WithLp.toLp 2 (fun q => (cvec H α T O v q.1) q.2) := by
  ext q
  show (gamma H α T O *ᵥ (fun k => v k)) q =
    (catalyst α (stepWeight α T J) (H (grid J T q.1)) (O q.1) *ᵥ
      (cayleyPrefix H α T J q.1 *ᵥ (fun k => v k))) q.2
  rw [Matrix.mulVec_mulVec]
  rfl

lemma querySum_gamma {J a n : ℕ} (H : ℝ → Mat (Bits n)) (α T : ℝ)
    (O : Fin J → Mat (Bits a × Bits n)) (v : Ket (Bits n)) :
    act (querySum O) (join v (act (gamma H α T O) v)) = join v (g0 H α T O v) := by
  rw [act_querySum, act_hamT, act_gamma]
  rfl

noncomputable def Pk (J a n : ℕ) (w : ℝ) (k : ℕ) (hk : k ≤ J) : Mat (Space J a n) :=
  (List.ofFn (fun i : Fin k => update J a n w ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)).foldl
    (fun acc R => R * acc) 1

lemma Pk_zero (J a n : ℕ) (w : ℝ) : Pk J a n w 0 (Nat.zero_le _) = 1 := by
  simp [Pk]

lemma Pk_succ (J a n : ℕ) (w : ℝ) (k : ℕ) (hk : k + 1 ≤ J) :
    Pk J a n w (k+1) hk = update J a n w ⟨k, by omega⟩ * Pk J a n w k (by omega) := by
  unfold Pk
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

lemma Pk_full (J a n : ℕ) (w : ℝ) : Pk J a n w J le_rfl = updates J a n w := rfl


lemma invariant (n a m : ℕ) (α β T : ℝ) (hα : 0 < α) (hT : 0 < T)
    (hw0 : 0 < stepWeight α T (2^m)) (hw : stepWeight α T (2^m) ≤ 1)
    (H : ℝ → Mat (Bits n)) (O : Fin (2^m) → Mat (Bits a × Bits n))
    (hH : IsHamiltonian H α β T) (hO : IsHAMT H α T O) (v : Ket (Bits n)) :
    ∀ k (hk : k ≤ 2^m),
      act (Pk (2^m) a n (stepWeight α T (2^m)) k hk) (join v (g0 H α T O v)) =
        join (act (cayleyPrefix H α T (2^m) k) v) (hvec H α T O v k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [Pk_zero, act_one, cayleyPrefix_zero, act_one]
    congr 1
  | succ k ih =>
    intro hk
    have hk' : k ≤ 2^m := by omega
    rw [Pk_succ _ _ _ _ k hk, act_mul, ih hk', act_update]
    have hmem := grid_mem (2^m) (by positivity) T hT k hk'
    obtain ⟨hKh, hKb⟩ := hH.1 _ hmem
    obtain ⟨hOh, hOu, hOb⟩ := hO ⟨k, by omega⟩
    obtain ⟨_, hid⟩ := lemma_3 (H (grid (2^m) T k)) (O ⟨k, by omega⟩) α (stepWeight α T (2^m))
      hα hw0 hw hKh hKb hOh hOu hOb
    have hblk : blk ⟨k, by omega⟩ (hvec H α T O v k) =
        act (O ⟨k, by omega⟩) (act (catalyst α (stepWeight α T (2^m)) (H (grid (2^m) T k))
          (O ⟨k, by omega⟩)) (act (cayleyPrefix H α T (2^m) k) v)) := by
      ext z
      simp [blk, hvec, g0, cvec]
    rw [hblk, hid]
    ext s
    rcases s with x | q
    · simp [join, cayleyPrefix_succ, act_mul]
    · by_cases hq : q.1 = ⟨k, by omega⟩
      · have hq' : q.1.val = k := by rw [hq]
        simp [join, hq, hvec, cvec]
      · have hq' : q.1.val ≠ k := fun h => hq (Fin.ext h)
        have e : (q.1.val < k) ↔ (q.1.val < k + 1) := by omega
        simp [join, hq, hvec, e]

lemma transducer_identity (n a m : ℕ) (α β T : ℝ) (hα : 0 < α) (hT : 0 < T)
    (hw0 : 0 < stepWeight α T (2^m)) (hw : stepWeight α T (2^m) ≤ 1)
    (H : ℝ → Mat (Bits n)) (O : Fin (2^m) → Mat (Bits a × Bits n))
    (hH : IsHamiltonian H α β T) (hO : IsHAMT H α T O) (v : Ket (Bits n)) :
    act (transducer (stepWeight α T (2^m)) O) (join v (act (gamma H α T O) v)) =
      join (act (cayleyProduct H α T (2^m)) v) (act (gamma H α T O) v) := by
  unfold transducer
  rw [act_mul, querySum_gamma, ← Pk_full, invariant n a m α β T hα hT hw0 hw H O hH hO v _ le_rfl]
  congr 1
  rw [act_gamma]
  ext q
  simp [hvec, q.1.isLt]

lemma prefix_iso (n a m : ℕ) (α β T : ℝ) (hα : 0 < α) (hT : 0 < T)
    (hw0 : 0 < stepWeight α T (2^m)) (hw : stepWeight α T (2^m) ≤ 1)
    (H : ℝ → Mat (Bits n)) (O : Fin (2^m) → Mat (Bits a × Bits n))
    (hH : IsHamiltonian H α β T) (hO : IsHAMT H α T O) (v : Ket (Bits n)) :
    ∀ k, k ≤ 2^m → ‖act (cayleyPrefix H α T (2^m) k) v‖ ^ 2 = ‖v‖ ^ 2 := by
  intro k
  induction k with
  | zero => intro _; rw [cayleyPrefix_zero, act_one]
  | succ k ih =>
    intro hk
    have hk' : k ≤ 2^m := by omega
    have hmem := grid_mem (2^m) (by positivity) T hT k hk'
    obtain ⟨hKh, hKb⟩ := hH.1 _ hmem
    obtain ⟨hOh, hOu, hOb⟩ := hO ⟨k, by omega⟩
    rw [cayleyPrefix_succ, act_mul, cayley_iso (H (grid (2^m) T k)) (O ⟨k, by omega⟩) α
      (stepWeight α T (2^m)) hα hw0 hw hKh hKb hOh hOu hOb, ih hk']

lemma gamma_bound (n a m : ℕ) (α β T : ℝ) (hα : 0 < α) (hT : 0 < T)
    (hw0 : 0 < stepWeight α T (2^m)) (hw : stepWeight α T (2^m) ≤ 1)
    (H : ℝ → Mat (Bits n)) (O : Fin (2^m) → Mat (Bits a × Bits n))
    (hH : IsHamiltonian H α β T) (hO : IsHAMT H α T O) (v : Ket (Bits n)) :
    ‖act (gamma H α T O) v‖ ^ 2 ≤ α * T * ‖v‖ ^ 2 := by
  have hc : ∀ i : Fin (2^m), ‖cvec H α T O v i‖ ^ 2 ≤ stepWeight α T (2^m) * ‖v‖ ^ 2 := by
    intro i
    have hmem := grid_mem (2^m) (by positivity) T hT i (le_of_lt i.isLt)
    obtain ⟨hKh, hKb⟩ := hH.1 _ hmem
    obtain ⟨hOh, hOu, hOb⟩ := hO i
    unfold cvec
    calc _ ≤ stepWeight α T (2^m) * ‖act (cayleyPrefix H α T (2^m) i) v‖ ^ 2 :=
          catalyst_bound α _ hw0.le _ hKh _ hOh hOu _
      _ = _ := by rw [prefix_iso n a m α β T hα hT hw0 hw H O hH hO v i (le_of_lt i.isLt)]
  have hsum : ‖act (gamma H α T O) v‖ ^ 2 = ∑ i : Fin (2^m), ‖cvec H α T O v i‖ ^ 2 := by
    rw [act_gamma, nsq_eq, Fintype.sum_prod_type, Complex.re_sum]
    congr 1
    funext i
    rw [nsq_eq]
  rw [hsum]
  calc ∑ i : Fin (2^m), ‖cvec H α T O v i‖ ^ 2
      ≤ ∑ _i : Fin (2^m), stepWeight α T (2^m) * ‖v‖ ^ 2 := Finset.sum_le_sum (fun i _ => hc i)
    _ = α * T * ‖v‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold stepWeight
      have h2 : ((2^m : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp

lemma gamma_opNorm (n a m : ℕ) (α β T : ℝ) (hα : 0 < α) (hT : 0 < T)
    (hw0 : 0 < stepWeight α T (2^m)) (hw : stepWeight α T (2^m) ≤ 1)
    (H : ℝ → Mat (Bits n)) (O : Fin (2^m) → Mat (Bits a × Bits n))
    (hH : IsHamiltonian H α β T) (hO : IsHAMT H α T O) :
    opNorm (gamma H α T O) ^ 2 ≤ α * T := by
  have hαT : 0 ≤ α * T := by positivity
  have hb : opNorm (gamma H α T O) ≤ Real.sqrt (α * T) := by
    unfold opNorm
    apply opNorm_le_of _ _ (Real.sqrt_nonneg _)
    intro v
    have h1 := gamma_bound n a m α β T hα hT hw0 hw H O hH hO v
    have h2 : (Real.sqrt (α * T) * ‖v‖) ^ 2 = α * T * ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hαT]
    rw [← h2] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h1
  have h0 : 0 ≤ opNorm (gamma H α T O) := norm_nonneg _
  calc opNorm (gamma H α T O) ^ 2 ≤ (Real.sqrt (α * T)) ^ 2 := by
        exact pow_le_pow_left₀ h0 hb 2
    _ = α * T := Real.sq_sqrt hαT


end P4W

/-- Proposition 4, p.16: a fixed one-query circuit, catalyst norm, and transducer identity. -/
theorem solution (n a m : ℕ) (α β T : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T) (hw : stepWeight α T (2^m) ≤ 1) :
    ∃ k : ℕ, ∃ c : ConstDepthUnitary.OCircuit (Wires (1+m+a+n) k) (1+m+a+n),
      c.IsStandard ∧ c.queries = 1 ∧
      (∀ O : Fin (2^m) → Mat (Bits a × Bits n),
        Implements c (controlledHAMT O) (physical m a n (transducer (stepWeight α T (2^m)) O))) ∧
      ∀ (H : ℝ → Mat (Bits n)) (O : Fin (2^m) → Mat (Bits a × Bits n)),
        IsHamiltonian H α β T → IsHAMT H α T O →
        opNorm (gamma H α T O)^2 ≤ α*T ∧ ∀ v : Ket (Bits n),
          act (transducer (stepWeight α T (2^m)) O) (join v (act (gamma H α T O) v)) =
            join (act (cayleyProduct H α T (2^m)) v) (act (gamma H α T O) v) := by
  have hw0 : 0 < stepWeight α T (2^m) := by unfold stepWeight; positivity
  obtain ⟨c, hc1, hc2, hc3⟩ := P4W.circuit_exists (1+m+a+n) (by omega)
    (physical m a n (updates (2^m) a n (stepWeight α T (2^m))))
    (P4W.physical_unitary m a n _ (P4W.updates_unitary _ a n _ hw0.le))
  refine ⟨0, c, hc1, hc2, fun O => ?_, fun H O hH hO => ⟨?_, fun v => ?_⟩⟩
  · have := hc3 (controlledHAMT O)
    unfold transducer
    rw [P4W.physical_mul, P4W.physical_querySum]
    exact this
  · exact P4W.gamma_opNorm n a m α β T hα hT hw0 hw H O hH hO
  · exact P4W.transducer_identity n a m α β T hα hT hw0 hw H O hH hO v
