-- Prove2me | solution 1 for RegChannelRenyi.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:05:37.829496+00:00
-- url     : https://prove2.me/submissions/103bc3e4-8d8d-4a46-8321-847ab8a50d8d

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology
open scoped MatrixOrder

noncomputable section

open RegChannelRenyi

namespace RC310

variable {n : Type} [Fintype n] [DecidableEq n]

lemma tr_mul_nonneg (X Y : Matrix n n ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  have hX0 : 0 ≤ X := Matrix.nonneg_iff_posSemidef.mpr hX
  set S := CFC.sqrt X with hS
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X hX0
  have hSh : Sᴴ = S := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg X)).star_eq
  have h1 : (X * Y).trace = (Sᴴ * Y * S).trace := by
    rw [← hSS, hSh, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1]
  have h2 := (hY.conjTranspose_mul_mul_same S).trace_nonneg
  exact (Complex.nonneg_iff.mp h2).1

lemma tr_mono (ρ X Y : Matrix n n ℂ) (hρ : ρ.PosSemidef) (h : X ≤ Y) :
    (ρ * X).trace.re ≤ (ρ * Y).trace.re := by
  have h2 : (Y - X).PosSemidef := Matrix.le_iff.mp h
  have h1 := tr_mul_nonneg ρ (Y - X) hρ h2
  have e : (ρ * (Y - X)).trace.re = (ρ * Y).trace.re - (ρ * X).trace.re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

lemma cont_fin (H : Matrix n n ℂ) (hH : H.IsHermitian) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ H) := by
  rw [hH.spectrum_real_eq_range_eigenvalues]
  exact (Set.finite_range _).continuousOn f

lemma proj_idem (I : Set ℝ) (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    specProj I H * specProj I H = specProj I H := by
  unfold specProj
  rw [← cfc_mul _ _ H (cont_fin H hH _) (cont_fin H hH _)]
  congr 1
  funext y
  by_cases hy : y ∈ I <;> simp [Set.indicator, hy]

lemma proj_herm (I : Set ℝ) (H : Matrix n n ℂ) : (specProj I H).IsHermitian := by
  unfold specProj
  exact cfc_predicate _ H

lemma proj_left (I : Set ℝ) (H : Matrix n n ℂ) (hH : H.IsHermitian) (ρ : Matrix n n ℂ)
    (hr : LinearMap.range ρ.mulVecLin ≤ LinearMap.range (specProj I H).mulVecLin) :
    specProj I H * ρ = ρ := by
  have hw : ∀ w : n → ℂ, specProj I H *ᵥ (ρ *ᵥ w) = ρ *ᵥ w := by
    intro w
    obtain ⟨u, hu⟩ := hr (LinearMap.mem_range_self ρ.mulVecLin w)
    simp only [Matrix.mulVecLin_apply] at hu
    rw [← hu, Matrix.mulVec_mulVec, proj_idem I H hH]
  ext i j
  have := congrFun (hw (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec] at this
  simpa [Matrix.mulVec_single_one] using this

lemma proj_right (I : Set ℝ) (H : Matrix n n ℂ) (hH : H.IsHermitian) (ρ : Matrix n n ℂ)
    (hρ : ρ.IsHermitian)
    (hr : LinearMap.range ρ.mulVecLin ≤ LinearMap.range (specProj I H).mulVecLin) :
    ρ * specProj I H = ρ := by
  have h := congrArg Matrix.conjTranspose (proj_left I H hH ρ hr)
  rw [Matrix.conjTranspose_mul, hρ.eq, (proj_herm I H).eq] at h
  exact h

/-- Comparison of traces against functions of `H` inside a spectral window. -/
lemma window (I : Set ℝ) (H : Matrix n n ℂ) (hH : H.IsHermitian) (ρ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef)
    (hr : LinearMap.range ρ.mulVecLin ≤ LinearMap.range (specProj I H).mulVecLin)
    (g h : ℝ → ℝ) (hgh : ∀ y ∈ I, g y ≤ h y) :
    (ρ * cfc g H).trace.re ≤ (ρ * cfc h H).trace.re := by
  have hL := proj_left I H hH ρ hr
  have hR := proj_right I H hH ρ hρ.1 hr
  have key : ∀ f : ℝ → ℝ, (ρ * cfc f H).trace =
      (ρ * cfc (fun y => I.indicator (fun _ => (1 : ℝ)) y * f y) H).trace := by
    intro f
    have e1 : cfc (fun y => I.indicator (fun _ => (1 : ℝ)) y * f y) H =
        specProj I H * cfc f H := by
      unfold specProj
      exact cfc_mul _ _ H (cont_fin H hH _) (cont_fin H hH _)
    rw [e1, ← Matrix.mul_assoc]
    conv_lhs => rw [← hR]
  rw [key g, key h]
  apply tr_mono ρ _ _ hρ
  refine cfc_mono (fun y _ => ?_) (cont_fin H hH _) (cont_fin H hH _)
  by_cases hy : y ∈ I
  · simp only [Set.indicator, hy, if_true, one_mul]
    exact hgh y hy
  · simp [Set.indicator, hy]


section Adj

variable {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]

lemma ofKraus_apply (M : κ → Matrix β α ℂ) (X : Matrix α α ℂ) :
    MatrixMap.of_kraus M M X = ∑ k, M k * X * (M k)ᴴ := by
  simp [MatrixMap.of_kraus, LinearMap.sum_apply]

lemma adj_kraus (M : κ → Matrix β α ℂ) (Y : Matrix β β ℂ) :
    adjointMap (MatrixMap.of_kraus M M) Y = ∑ k, (M k)ᴴ * Y * M k := by
  ext i j
  simp only [adjointMap, Matrix.of_apply, ofKraus_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply]
  simp only [star_sum, star_mul', star_star, Finset.sum_mul]
  have h1 : ∀ (k : κ) (p q : β), (∑ u, ∑ v, star (M k p v) *
      star (if i = v ∧ j = u then (1 : ℂ) else 0) * M k q u * Y p q) =
      star (M k p i) * Y p q * M k q j := by
    intro k p q
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [and_self, if_true, star_one, mul_one]
        ring
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero (fun v _ => ?_)
      simp [Ne.symm hb]
    · simp
  refine Eq.trans (Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ =>
    Finset.sum_congr rfl (fun k _ => h1 k p q)))) ?_
  have e1 : ∀ p : β, ∑ q : β, ∑ k : κ, star (M k p i) * Y p q * M k q j =
      ∑ k : κ, ∑ q : β, star (M k p i) * Y p q * M k q j := fun p => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun p _ => e1 p), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact Finset.sum_comm


end Adj

section Adj2

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma adj_add (G : MatrixMap α β ℂ) (Y Z : Matrix β β ℂ) :
    adjointMap G (Y + Z) = adjointMap G Y + adjointMap G Z := by
  ext i j
  simp only [adjointMap, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma adj_smul (G : MatrixMap α β ℂ) (c : ℝ) (Y : Matrix β β ℂ) :
    adjointMap G (c • Y) = c • adjointMap G Y := by
  ext i j
  simp only [adjointMap, Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [Complex.real_smul, Complex.real_smul]
  ring

lemma adj_one (G : MatrixMap α β ℂ) (hG : G.IsTracePreserving) : adjointMap G 1 = 1 := by
  ext i j
  simp only [adjointMap, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h := hG (Matrix.single i j 1)
  have h2 : ∑ k, star (G (Matrix.single i j 1) k k) = star ((G (Matrix.single i j 1)).trace) := by
    simp [Matrix.trace, star_sum]
  rw [h2, h]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.trace, Matrix.single_apply]
  · rw [if_neg hij]
    have : (Matrix.single i j (1 : ℂ)).trace = 0 := by
      simp [Matrix.trace, Matrix.single_apply, hij]
    rw [this, star_zero]

lemma adj_psd (G : MatrixMap α β ℂ) (hG : G.IsCompletelyPositive) (Y : Matrix β β ℂ)
    (hY : Y.PosSemidef) : (adjointMap G Y).PosSemidef := by
  obtain ⟨M, hM⟩ := MatrixMap.IsCompletelyPositive.exists_kraus G hG
  rw [hM, adj_kraus]
  exact Matrix.posSemidef_sum _ (fun k _ => hY.conjTranspose_mul_mul_same (M k))

end Adj2


section CFCfacts

variable {n : Type} [Fintype n] [DecidableEq n]

lemma posdef_lb (T : Matrix n n ℂ) (hT : T.PosDef) : ∃ c > 0, ∀ x ∈ spectrum ℝ T, c ≤ x := by
  set S : Finset ℝ := insert 1 (Finset.univ.image hT.1.eigenvalues) with hS
  have hne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hne, ?_, ?_⟩
  · have hm : S.min' hne ∈ insert 1 (Finset.univ.image hT.1.eigenvalues) := Finset.min'_mem S hne
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      rw [← hi]
      exact hT.eigenvalues_pos i
  · intro x hx
    rw [hT.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

lemma cont_fin' (H : Matrix n n ℂ) (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    ContinuousOn g (f '' spectrum ℝ H) := by
  rw [hH.spectrum_real_eq_range_eigenvalues]
  exact ((Set.finite_range _).image f).continuousOn g

lemma exp_log_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) (hpos : ∀ x ∈ spectrum ℝ A, 0 < x) :
    cfc Real.exp (mlog A) = A := by
  have hA' : IsSelfAdjoint A := hA
  unfold mlog
  rw [← cfc_comp Real.exp Real.log A hA' (cont_fin' A hA _ _) (cont_fin A hA _)]
  conv_rhs => rw [← cfc_id ℝ A hA']
  apply cfc_congr
  intro x hx
  simp [Real.exp_log (hpos x hx)]

lemma cfc_of_exp (A : Matrix n n ℂ) (hA : A.IsHermitian) (hpos : ∀ x ∈ spectrum ℝ A, 0 < x)
    (g : ℝ → ℝ) : cfc g A = cfc (fun y => g (Real.exp y)) (mlog A) := by
  have hH : (mlog A).IsHermitian := cfc_predicate _ A
  have hH' : IsSelfAdjoint (mlog A) := hH
  have := cfc_comp g Real.exp (mlog A) hH' (cont_fin' _ hH _ _) (cont_fin _ hH _)
  rw [exp_log_eq A hA hpos] at this
  exact this.symm

lemma affine_cfc (X : Matrix n n ℂ) (hX : X.IsHermitian) (l : ℝ) (f : ℝ → ℝ) :
    cfc (fun y => l * f y + 1) X = l • cfc f X + 1 := by
  rw [cfc_add X (fun y => l * f y) (fun _ => (1 : ℝ)) (cont_fin X hX _) (cont_fin X hX _),
    cfc_const_mul l f X (cont_fin X hX _), cfc_const_one ℝ X (show IsSelfAdjoint X from hX)]

lemma tr_alg (ρ : Matrix n n ℂ) (t : ℝ) :
    (ρ * (algebraMap ℝ (Matrix n n ℂ)) t).trace.re = t * ρ.trace.re := by
  rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
  simp

lemma tr_smul' (ρ X : Matrix n n ℂ) (t : ℝ) :
    (ρ * (t • X)).trace.re = t * (ρ * X).trace.re := by
  rw [Matrix.mul_smul, Matrix.trace_smul]
  simp

end CFCfacts


lemma adj_sub {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (G : MatrixMap α β ℂ) (Y Z : Matrix β β ℂ) :
    adjointMap G (Y - Z) = adjointMap G Y - adjointMap G Z := by
  have := adj_add G (Y - Z) Z
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

end RC310

open RC310 in
theorem solution {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype r] [DecidableEq r] (E F : MatrixMap a b ℂ) (hE : IsCPTP E) (hF : IsCPTP F)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (T : Matrix (r × b) (r × b) ℂ) (hT : T.PosDef)
    (ρ : Matrix (r × a) (r × a) ℂ) (hρ : IsDensity ρ) (L : ℝ)
    (hconf : IsConfined ρ (mlog (adjointMap (idTensor r F) T)) L) :
    ∃ l : ℝ, 0 < l ∧
      (ρ * adjointMap (idTensor r F) (l • T + 1)).trace.re ≤ Real.exp L + 1 ∧
      qfun E F s T ρ ≤ qfun E F s (l • T + 1) ρ + Real.log 2 := by
  obtain ⟨_, _, hL0, x, hrange⟩ := hconf
  have hGcp : (idTensor r F).IsCompletelyPositive :=
    MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hF.1
  have hGtp : (idTensor r F).IsTracePreserving :=
    MatrixMap.IsTracePreserving.kron MatrixMap.IsTracePreserving.id hF.2
  have hGEcp : (idTensor r E).IsCompletelyPositive :=
    MatrixMap.IsCompletelyPositive.kron MatrixMap.IsCompletelyPositive.id hE.1
  have hGEtp : (idTensor r E).IsTracePreserving :=
    MatrixMap.IsTracePreserving.kron MatrixMap.IsTracePreserving.id hE.2
  set A := adjointMap (idTensor r F) T with hAdef
  obtain ⟨c, hc0, hcT⟩ := posdef_lb T hT
  have hTsa : IsSelfAdjoint T := hT.1
  have hcT' : algebraMap ℝ _ c ≤ T := (algebraMap_le_iff_le_spectrum hTsa).mpr hcT
  have hAc : (A - algebraMap ℝ _ c).PosSemidef := by
    have h1 : A - algebraMap ℝ (Matrix (r × a) (r × a) ℂ) c =
        adjointMap (idTensor r F) (T - algebraMap ℝ _ c) := by
      rw [adj_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, adj_smul,
        adj_one _ hGtp]
    rw [h1]
    exact adj_psd _ hGcp _ (Matrix.le_iff.mp hcT')
  have hAH : A.IsHermitian := (adj_psd _ hGcp T hT.posSemidef).1
  have hAsa : IsSelfAdjoint A := hAH
  have hAspec : ∀ y ∈ spectrum ℝ A, c ≤ y :=
    (algebraMap_le_iff_le_spectrum hAsa).mp (Matrix.le_iff.mpr hAc)
  have hApos : ∀ y ∈ spectrum ℝ A, 0 < y := fun y hy => lt_of_lt_of_le hc0 (hAspec y hy)
  have hHH : (mlog A).IsHermitian := cfc_predicate _ A
  have hHsa : IsSelfAdjoint (mlog A) := hHH
  set l := Real.exp (-x) with hl
  have hl0 : 0 < l := Real.exp_pos _
  have hwin := fun (g h : ℝ → ℝ) (hgh : ∀ y ∈ Set.Icc x (x + L), g y ≤ h y) =>
    window (Set.Icc x (x + L)) (mlog A) hHH ρ hρ.1 hrange g h hgh
  have hρtr : ρ.trace.re = 1 := by rw [hρ.2]; simp
  have hconst : ∀ t : ℝ, (ρ * cfc (fun _ => t) (mlog A)).trace.re = t := by
    intro t
    rw [cfc_const t (mlog A) hHsa, tr_alg, hρtr, mul_one]
  have hadjS : adjointMap (idTensor r F) (l • T + 1) = l • A + 1 := by
    rw [adj_add, adj_smul, adj_one _ hGtp]
  have hA_H : A = cfc Real.exp (mlog A) := (exp_log_eq A hAH hApos).symm
  have hS_H : l • A + 1 = cfc (fun y => l * Real.exp y + 1) (mlog A) := by
    rw [affine_cfc (mlog A) hHH l Real.exp, ← hA_H]
  have hlexp : ∀ y, l * Real.exp y = Real.exp (y - x) := by
    intro y
    rw [hl, ← Real.exp_add]
    ring_nf
  refine ⟨l, hl0, ?_, ?_⟩
  · rw [hadjS, hS_H]
    have h1 := hwin (fun y => l * Real.exp y + 1) (fun _ => Real.exp L + 1) (fun y hy => by
      rw [hlexp]
      have : y - x ≤ L := by linarith [hy.2]
      linarith [Real.exp_le_exp.mpr this])
    rw [hconst] at h1
    exact h1
  · have hs : s ≠ 0 := ne_of_gt hs0
    simp only [qfun, if_neg hs]
    rw [hadjS]
    -- the four traces
    have hGEρ : (idTensor r E ρ).PosSemidef :=
      (MatrixMap.IsCompletelyPositive.IsPositive hGEcp) hρ.1
    have hGEtr : (idTensor r E ρ).trace.re = 1 := by rw [hGEtp ρ, hρ.2]; simp
    -- numerator of T
    have hNT : c ^ s ≤ (idTensor r E ρ * mpow T s).trace.re := by
      have h1 : algebraMap ℝ (Matrix (r × b) (r × b) ℂ) (c ^ s) ≤ mpow T s :=
        algebraMap_le_cfc (fun x => x ^ s) (c ^ s) T
          (fun y hy => Real.rpow_le_rpow hc0.le (hcT y hy) hs0.le) (cont_fin T hT.1 _) hTsa
      have h2 := tr_mono _ _ _ hGEρ h1
      rw [tr_alg, hGEtr, mul_one] at h2
      exact h2
    have hcs : 0 < c ^ s := Real.rpow_pos_of_pos hc0 s
    have hNT0 : 0 < (idTensor r E ρ * mpow T s).trace.re := lt_of_lt_of_le hcs hNT
    -- numerator of S
    have hTS : l ^ s • mpow T s ≤ mpow (l • T + 1) s := by
      have e1 : l • T + 1 = cfc (fun y => l * (fun z : ℝ => z) y + 1) T := by
        rw [affine_cfc T hT.1 l (fun z : ℝ => z), cfc_id' ℝ T hTsa]
      have e2 : mpow (l • T + 1) s = cfc (fun y => (l * y + 1) ^ s) T := by
        unfold mpow
        rw [e1, ← cfc_comp (fun x => x ^ s) (fun y => l * (fun z : ℝ => z) y + 1) T hTsa
          (cont_fin' T hT.1 _ _) (cont_fin T hT.1 _)]
        rfl
      have e3 : l ^ s • mpow T s = cfc (fun y => l ^ s * y ^ s) T := by
        unfold mpow
        rw [cfc_const_mul (l ^ s) (fun x => x ^ s) T (cont_fin T hT.1 _)]
      rw [e2, e3]
      refine cfc_mono (fun y hy => ?_) (cont_fin T hT.1 _) (cont_fin T hT.1 _)
      have hy0 : 0 < y := lt_of_lt_of_le hc0 (hcT y hy)
      rw [← Real.mul_rpow hl0.le hy0.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hs0.le
    have hNS : l ^ s * (idTensor r E ρ * mpow T s).trace.re ≤
        (idTensor r E ρ * mpow (l • T + 1) s).trace.re := by
      have := tr_mono _ _ _ hGEρ hTS
      rw [tr_smul'] at this
      exact this
    -- denominators
    have eA : mpow A s = cfc (fun y => Real.exp y ^ s) (mlog A) := by
      unfold mpow
      exact cfc_of_exp A hAH hApos (fun x => x ^ s)
    have eS : mpow (l • A + 1) s = cfc (fun y => (l * Real.exp y + 1) ^ s) (mlog A) := by
      unfold mpow
      rw [hS_H, ← cfc_comp (fun x => x ^ s) (fun y => l * Real.exp y + 1) (mlog A) hHsa
        (cont_fin' _ hHH _ _) (cont_fin _ hHH _)]
      rfl
    have hDT : Real.exp (s * x) ≤ (ρ * mpow A s).trace.re := by
      rw [eA]
      have h1 := hwin (fun _ => Real.exp (s * x)) (fun y => Real.exp y ^ s) (fun y hy => by
        rw [← Real.exp_mul]
        apply Real.exp_le_exp.mpr
        nlinarith [hy.1])
      rw [hconst] at h1
      exact h1
    have hDT0 : 0 < (ρ * mpow A s).trace.re := lt_of_lt_of_le (Real.exp_pos _) hDT
    have hDS1 : 1 ≤ (ρ * mpow (l • A + 1) s).trace.re := by
      rw [eS]
      have h1 := hwin (fun _ => 1) (fun y => (l * Real.exp y + 1) ^ s) (fun y hy => by
        apply Real.one_le_rpow _ hs0.le
        have : 0 < l * Real.exp y := mul_pos hl0 (Real.exp_pos y)
        linarith)
      rw [hconst] at h1
      exact h1
    have hDS0 : 0 < (ρ * mpow (l • A + 1) s).trace.re := lt_of_lt_of_le one_pos hDS1
    have hDS : (ρ * mpow (l • A + 1) s).trace.re ≤
        2 ^ s * l ^ s * (ρ * mpow A s).trace.re := by
      rw [eS, eA, ← tr_smul']
      rw [← cfc_const_mul (2 ^ s * l ^ s) (fun y => Real.exp y ^ s) (mlog A) (cont_fin _ hHH _)]
      refine hwin _ _ (fun y hy => ?_)
      have h1 : 1 ≤ l * Real.exp y := by
        rw [hlexp]
        exact Real.one_le_exp (by linarith [hy.1])
      have h2 : l * Real.exp y + 1 ≤ 2 * (l * Real.exp y) := by linarith
      calc (l * Real.exp y + 1) ^ s ≤ (2 * (l * Real.exp y)) ^ s :=
            Real.rpow_le_rpow (by positivity) h2 hs0.le
        _ = 2 ^ s * l ^ s * Real.exp y ^ s := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              Real.mul_rpow hl0.le (Real.exp_pos y).le]
            ring
    -- final inequality
    set NT := (idTensor r E ρ * mpow T s).trace.re with hNTd
    set DT := (ρ * mpow A s).trace.re with hDTd
    set NS := (idTensor r E ρ * mpow (l • T + 1) s).trace.re with hNSd
    set DS := (ρ * mpow (l • A + 1) s).trace.re with hDSd
    have hls : 0 < l ^ s := Real.rpow_pos_of_pos hl0 s
    have h2s : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos two_pos s
    have hq : NT / DT / 2 ^ s ≤ NS / DS := by
      rw [div_div, div_le_div_iff₀ (by positivity) hDS0]
      calc NT * DS ≤ NT * (2 ^ s * l ^ s * DT) := by
            exact mul_le_mul_of_nonneg_left hDS hNT0.le
        _ = (l ^ s * NT) * (DT * 2 ^ s) := by ring
        _ ≤ NS * (DT * 2 ^ s) := by
            exact mul_le_mul_of_nonneg_right hNS (by positivity)
    have hq0 : 0 < NT / DT / 2 ^ s := by positivity
    have hlog : Real.log (NT / DT) - s * Real.log 2 ≤ Real.log (NS / DS) := by
      have := Real.log_le_log hq0 hq
      rw [Real.log_div (by positivity) h2s.ne', Real.log_rpow two_pos] at this
      exact this
    have : (1 / s) * Real.log (NT / DT) ≤ (1 / s) * Real.log (NS / DS) + Real.log 2 := by
      have h1 : (1 / s) * (Real.log (NT / DT) - s * Real.log 2) ≤ (1 / s) * Real.log (NS / DS) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h2 : (1 / s) * (Real.log (NT / DT) - s * Real.log 2) =
          (1 / s) * Real.log (NT / DT) - Real.log 2 := by
        field_simp
      linarith
    exact this
