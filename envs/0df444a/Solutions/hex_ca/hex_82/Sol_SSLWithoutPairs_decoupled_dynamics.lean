-- Prove2me | solution 1 for SSLWithoutPairs.decoupled_dynamics
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:08:33.002637+00:00
-- url     : https://prove2.me/submissions/ed012983-fe48-466b-b070-cbcdafec46bf

import Mathlib
import Definitions.hex_35.hex_94.Def_SSLWithoutPairs_Basic

open MeasureTheory ProbabilityTheory Filter Topology Matrix

namespace SSLWithoutPairs

theorem _root_.solution {d : ℕ} (αp σ η : ℝ) (hαp : 0 < αp) (hη : 0 ≤ η) (τ : ℝ → ℝ)
    (hτ : ContinuousOn τ (Set.Ici 0)) (F Wp : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hdWp : HasMatDerivOn Wp (fun t => symFlowWp αp σ η (τ t) (Wp t) (F t)))
    (hdF : HasMatDerivOn F (fun t => symFlowF σ η (τ t) (Wp t) (F t)))
    (U : Matrix.orthogonalGroup (Fin d) ℝ) (p₀ s₀ : Fin d → ℝ)
    (hWp0 : Wp 0 = (U : Matrix (Fin d) (Fin d) ℝ) * diagonal p₀ * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ)
    (hF0 : F 0 = (U : Matrix (Fin d) (Fin d) ℝ) * diagonal s₀ * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ) :
    ∃ p s : ℝ → Fin d → ℝ, p 0 = p₀ ∧ s 0 = s₀ ∧
      (∀ t : ℝ, 0 ≤ t →
        Wp t = (U : Matrix (Fin d) (Fin d) ℝ) * diagonal (p t) * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ ∧
        F t = (U : Matrix (Fin d) (Fin d) ℝ) * diagonal (s t) * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ j,
        HasDerivWithinAt (fun r => p r j) (modeFlowP αp σ η (τ t) (p t j) (s t j)) (Set.Ici 0) t ∧
        HasDerivWithinAt (fun r => s r j) (modeFlowS σ η (τ t) (p t j) (s t j)) (Set.Ici 0) t) ∧
      (∀ (n₁ : ℕ) (β : ℝ) (W Wa W' : ℝ → Matrix (Fin d) (Fin n₁) ℝ) (τ' : ℝ → ℝ), 0 < β →
        (∀ t : ℝ, 0 ≤ t → F t = W t * (W t)ᵀ) → (∀ t : ℝ, 0 ≤ t → Wa t = τ t • W t) →
        HasMatDerivOn W W' → HasMatDerivOn Wa (fun t => β • (W t - Wa t)) →
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt τ (τ' t) (Set.Ici 0) t) →
        ∀ t : ℝ, 0 ≤ t → ∀ j, s t j * τ' t =
          β * (1 - τ t) * s t j - τ t * modeFlowS σ η (τ t) (p t j) (s t j) / 2) := by
  classical
  let A : Matrix (Fin d) (Fin d) ℝ := U
  have leftInv : Aᵀ * A = 1 := by simpa [A, Matrix.star_eq_conjTranspose] using U.property.1
  have rightInv : A * Aᵀ = 1 := by simpa [A, Matrix.star_eq_conjTranspose] using U.property.2
  let C := fun (M : Matrix (Fin d) (Fin d) ℝ) => A * M * Aᵀ
  have cm (M N : Matrix (Fin d) (Fin d) ℝ) : C M * C N = C (M * N) := by
    dsimp [C]
    calc
      _ = A * M * (Aᵀ * A) * N * Aᵀ := by noncomm_ring
      _ = _ := by rw [leftInv]; simp [mul_assoc]
  have ca (M N : Matrix (Fin d) (Fin d) ℝ) : C M + C N = C (M+N) := by simp [C, mul_add, add_mul]
  have cd (M N : Matrix (Fin d) (Fin d) ℝ) : C M - C N = C (M-N) := by simp [C, mul_sub, sub_mul]
  have cs (r : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : r • C M = C (r • M) := by simp [C]
  have diagP (t : ℝ) (p s : Fin d → ℝ) :
      symFlowWp αp σ η (τ t) (C (diagonal p)) (C (diagonal s)) =
      C (diagonal fun j => modeFlowP αp σ η (τ t) (p j) (s j)) := by
    unfold symFlowWp
    rw [cm, cm, ca, cs, cs, ca, cs, cd]
    congr 1
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add, ← diagonal_smul,
      ← diagonal_smul, diagonal_add, ← diagonal_smul, diagonal_sub]
    congr 1
    funext j
    simp [modeFlowP]; ring
  have diagF (t : ℝ) (p s : Fin d → ℝ) :
      symFlowF σ η (τ t) (C (diagonal p)) (C (diagonal s)) =
      C (diagonal fun j => modeFlowS σ η (τ t) (p j) (s j)) := by
    unfold symFlowF
    simp only [cm, ca, cs, cd]
    congr 1
    simp only [diagonal_mul_diagonal, diagonal_add, ← diagonal_smul, diagonal_sub]
    congr 1
    funext j
    simp [modeFlowS]; ring
  let B := fun (M : Matrix (Fin d) (Fin d) ℝ) => Aᵀ * M * A
  have recover (M : Matrix (Fin d) (Fin d) ℝ) : B (C M) = M := by
    dsimp [B,C]
    calc
      _ = (Aᵀ*A) * M * (Aᵀ*A) := by noncomm_ring
      _ = _ := by rw [leftInv]; simp
  have derivB (M M' : ℝ → Matrix (Fin d) (Fin d) ℝ) (hm : HasMatDerivOn M M') :
      HasMatDerivOn (fun t => B (M t)) (fun t => B (M' t)) := by
    intro t ht i j
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply]
    exact HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ =>
      (HasDerivWithinAt.fun_sum (u := Finset.univ) (fun l _ =>
        (hm t ht l k).const_mul (A l i))).mul_const (A k j))
  let p := fun t j => B (Wp t) j j
  let s := fun t j => B (F t) j j
  suffices inv : ∀ t, 0 ≤ t → Wp t = C (diagonal (p t)) ∧ F t = C (diagonal (s t)) by
    have modes (t : ℝ) (ht : 0 ≤ t) (j : Fin d) :
        HasDerivWithinAt (fun r => p r j) (modeFlowP αp σ η (τ t) (p t j) (s t j)) (Set.Ici 0) t ∧
        HasDerivWithinAt (fun r => s r j) (modeFlowS σ η (τ t) (p t j) (s t j)) (Set.Ici 0) t := by
      obtain ⟨h1,h2⟩ := inv t ht
      constructor
      · apply (derivB _ _ hdWp t ht j j).congr_deriv
        dsimp only
        rw [h1,h2,diagP,recover,diagonal_apply_eq]
      · apply (derivB _ _ hdF t ht j j).congr_deriv
        dsimp only
        rw [h1,h2,diagF,recover,diagonal_apply_eq]
    refine ⟨p,s,?_,?_,inv,modes,?_⟩
    · change (fun j => B (Wp 0) j j) = _
      rw [show Wp 0 = C (diagonal p₀) from hWp0, recover]
      simp
    · change (fun j => B (F 0) j j) = _
      rw [show F 0 = C (diagonal s₀) from hF0, recover]
      simp
    intro n β W Wa W' τ' hb hf ha hw hwa hτ' t ht j
    let Z := fun r => Aᵀ * W r
    let Z' := fun r => Aᵀ * W' r
    have dz (k : Fin n) : HasDerivWithinAt (fun r => Z r j k) (Z' t j k) (Set.Ici 0) t :=
      HasDerivWithinAt.fun_sum (u := Finset.univ) (fun l _ => (hw t ht l k).const_mul (A l j))
    have sEq (r : ℝ) (hr : 0 ≤ r) : s r j = ∑ k, Z r j k ^ 2 := by
      have prod : B (F r) = Z r * (Z r)ᵀ := by
        dsimp [B,Z]
        rw [hf r hr,Matrix.transpose_mul,Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      change B (F r) j j = _
      simp [prod,Matrix.mul_apply,pow_two]
    have ds := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ => (dz k).pow 2)
    have dval := (uniqueDiffOn_Ici 0 t ht).eq_deriv _
      ((modes t ht j).2.congr (fun r hr => (sEq r hr).symm) (sEq t ht).symm) ds
    have ema (l : Fin d) (k : Fin n) :
        τ t * W' t l k = (β*(1-τ t)-τ' t)*W t l k := by
      have h := ((hτ' t ht).mul (hw t ht l k)).congr
        (f₁ := fun r => Wa r l k) (fun r hr => by rw [ha r hr]; rfl) (by rw [ha t ht]; rfl)
      have h' := (uniqueDiffOn_Ici 0 t ht).eq_deriv _ h (hwa t ht l k)
      dsimp only at h'
      rw [ha t ht] at h'
      simp [Matrix.smul_apply, Matrix.sub_apply] at h'
      linarith
    have emaZ (k : Fin n) : τ t * Z' t j k = (β*(1-τ t)-τ' t)*Z t j k := by
      simp only [Z,Z',Matrix.mul_apply,Finset.mul_sum,Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro l _
      linear_combination (A l j) * ema l k
    rw [dval, sEq t ht]
    simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one, Finset.mul_sum,Finset.sum_mul,Finset.sum_div,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    linear_combination (Z t j k) * emaZ k
  let P := fun t => B (Wp t)
  let L := fun t => B (F t)
  have bm (M N : Matrix (Fin d) (Fin d) ℝ) : B (M*N) = B M * B N := by
    dsimp [B]
    calc
      _ = Aᵀ*M*(A*Aᵀ)*N*A := by rw [rightInv]; noncomm_ring
      _ = _ := by noncomm_ring
  have bp (t : ℝ) : B (symFlowWp αp σ η (τ t) (Wp t) (F t)) = symFlowWp αp σ η (τ t) (P t) (L t) := by
    simp only [symFlowWp,P,L,B, mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]
    dsimp [B] at bm
    rw [bm,bm]
  have bf (t : ℝ) : B (symFlowF σ η (τ t) (Wp t) (F t)) = symFlowF σ η (τ t) (P t) (L t) := by
    simp only [symFlowF,P,L,B,mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]
    dsimp [B] at bm
    simp only [bm]
  have dp : HasMatDerivOn P (fun t => symFlowWp αp σ η (τ t) (P t) (L t)) := by
    intro t ht i j
    simpa only [← bp] using derivB _ _ hdWp t ht i j
  have dl : HasMatDerivOn L (fun t => symFlowF σ η (τ t) (P t) (L t)) := by
    intro t ht i j
    simpa only [← bf] using derivB _ _ hdF t ht i j
  let E := (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)
  let field : ℝ × E → E := fun q =>
    (symFlowWp αp σ η q.1 q.2.1 q.2.2, symFlowF σ η q.1 q.2.1 q.2.2)
  have smooth : ContDiff ℝ 1 (field : ℝ × E → E) := by
    apply ContDiff.prodMk
    · apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      change ContDiff ℝ 1 (fun q : ℝ × E =>
        -(αp/2*(1+σ^2))*((∑ k, q.2.1 i k*q.2.2 k j)+(∑ k, q.2.2 i k*q.2.1 k j)) +
        (αp*q.1)*q.2.2 i j-η*q.2.1 i j)
      dsimp [E]
      fun_prop
    · apply contDiff_pi.mpr
      intro i
      apply contDiff_pi.mpr
      intro j
      change ContDiff ℝ 1 (fun q : ℝ × E =>
        -(1+σ^2)*((∑ k, (∑ l, q.2.1 i l*q.2.1 l k)*q.2.2 k j)+
          (∑ k, q.2.2 i k*(∑ l, q.2.1 k l*q.2.1 l j))) +
        q.1*((∑ k, q.2.1 i k*q.2.2 k j)+(∑ k, q.2.2 i k*q.2.1 k j)) -
        (2*η)*q.2.2 i j)
      dsimp [E]
      fun_prop
  have uniq (v w : ℝ → E)
      (hv : ∀ t, 0 ≤ t → HasDerivWithinAt v (field (τ t,v t)) (Set.Ici 0) t)
      (hw : ∀ t, 0 ≤ t → HasDerivWithinAt w (field (τ t,w t)) (Set.Ici 0) t)
      (h0 : v 0 = w 0) (T : ℝ) (hT : 0 ≤ T) : v T = w T := by
    let J := Set.Icc 0 T
    have sub : J ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    have cv : ContinuousOn v J := fun t ht => ((hv t ht.1).continuousWithinAt).mono sub
    have cw : ContinuousOn w J := fun t ht => ((hw t ht.1).continuousWithinAt).mono sub
    let S := (fun t => (τ t,v t)) '' J ∪ (fun t => (τ t,w t)) '' J
    have hs : IsCompact S := (isCompact_Icc.image_of_continuousOn ((hτ.mono sub).prodMk cv)).union
      (isCompact_Icc.image_of_continuousOn ((hτ.mono sub).prodMk cw))
    obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs smooth.locallyLipschitz.locallyLipschitzOn
    have hsol := ODE_solution_unique_of_mem_Icc_right (v := fun t x => field (τ t,x))
      (s := fun t => {x | (τ t,x) ∈ S}) (a := 0) (b := T) (K := K)
      (fun t _ => LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by
        simpa only [dist_prod_same_left] using hK.dist_le_mul (x := (τ t,x)) (y := (τ t,y)) hx hy))
      cv (fun t ht => (hv t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1))
      (fun t ht => Or.inl ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩)
      cw (fun t ht => (hw t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1))
      (fun t ht => Or.inr ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩) h0
    exact hsol ⟨hT,le_rfl⟩
  have p0 : P 0 = diagonal p₀ := by change B (Wp 0) = _; rw [show Wp 0 = C (diagonal p₀) from hWp0,recover]
  have l0 : L 0 = diagonal s₀ := by change B (F 0) = _; rw [show F 0 = C (diagonal s₀) from hF0,recover]
  intro t ht
  have off (i j : Fin d) (hij : i ≠ j) : P t i j = 0 ∧ L t i j = 0 := by
    let e := fun k : Fin d => if k = i then (-1:ℝ) else 1
    let R : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun M k l => e k*M k l*e l
    have sq (k : Fin d) : e k * e k = 1 := by by_cases h : k = i <;> simp [e,h]
    have rm (M N : Matrix (Fin d) (Fin d) ℝ) : R (M*N) = R M * R N := by
      ext k l
      simp only [R,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      linear_combination - e k * M k b * N b l * e l * sq b
    have ra (M N : Matrix (Fin d) (Fin d) ℝ) : R (M+N) = R M+R N := by
      ext k l
      change e k*(M k l+N k l)*e l = e k*M k l*e l+e k*N k l*e l
      ring
    have rs (M N : Matrix (Fin d) (Fin d) ℝ) : R (M-N) = R M-R N := by
      ext k l
      change e k*(M k l-N k l)*e l = e k*M k l*e l-e k*N k l*e l
      ring
    have rc (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : R (c • M) = c • R M := by
      ext k l
      change e k*(c*M k l)*e l = c*(e k*M k l*e l)
      ring
    have rd (v : Fin d → ℝ) : R (diagonal v) = diagonal v := by
      ext k l
      by_cases h : k = l
      · subst l; simp only [R, diagonal_apply_eq]; linear_combination v k * sq k
      · simp [R,diagonal_apply_ne _ h]
    have rp (s : ℝ) : R (symFlowWp αp σ η (τ s) (P s) (L s)) =
        symFlowWp αp σ η (τ s) (R (P s)) (R (L s)) := by simp only [symFlowWp, ra,rm,rs,rc]
    have rf (s : ℝ) : R (symFlowF σ η (τ s) (P s) (L s)) =
        symFlowF σ η (τ s) (R (P s)) (R (L s)) := by simp only [symFlowF, ra,rm,rs,rc]
    have h := uniq (fun r => (P r,L r)) (fun r => (R (P r),R (L r)))
      (fun r hr => (hasDerivWithinAt_pi.mpr (fun k => hasDerivWithinAt_pi.mpr (dp r hr k))).prodMk
        (hasDerivWithinAt_pi.mpr (fun k => hasDerivWithinAt_pi.mpr (dl r hr k))))
      (fun r hr => by
        dsimp only [field,Prod.fst,Prod.snd]
        rw [← rp, ← rf]
        exact (hasDerivWithinAt_pi.mpr (fun k => hasDerivWithinAt_pi.mpr (fun l =>
          ((dp r hr k l).const_mul (e k)).mul_const (e l)))).prodMk
          (hasDerivWithinAt_pi.mpr (fun k => hasDerivWithinAt_pi.mpr (fun l =>
            ((dl r hr k l).const_mul (e k)).mul_const (e l)))))
      (by simp [p0,l0,rd]) t ht
    have h1 := congrArg (fun q : E => q.1 i j) h
    have h2 := congrArg (fun q : E => q.2 i j) h
    simp [R,e,Ne.symm hij] at h1 h2
    exact ⟨by linarith,by linarith⟩
  have diag (M : Matrix (Fin d) (Fin d) ℝ) (h : ∀ i j, i ≠ j → M i j = 0) :
      M = diagonal (fun i => M i i) := by
    ext i j
    by_cases he : i = j
    · subst j; simp
    · simp [diagonal_apply_ne _ he,h i j he]
  have undo (N : Matrix (Fin d) (Fin d) ℝ) : C (B N) = N := by
    dsimp [C,B]
    calc
      _ = (A*Aᵀ)*N*(A*Aᵀ) := by noncomm_ring
      _ = _ := by rw [rightInv]; simp
  exact ⟨(undo _).symm.trans (congrArg C (diag (P t) (fun i j h => (off i j h).1))),
    (undo _).symm.trans (congrArg C (diag (L t) (fun i j h => (off i j h).2)))⟩

end SSLWithoutPairs
