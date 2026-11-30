-- Prove2me | solution 2 for GlobalTheory.OneMapRef.RealMove.adele_ext
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T05:11:26.60621+00:00
-- url     : https://prove2.me/submissions/2c3dd403-45d8-4ecb-9c1a-3843161ab157

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqNegOfCommute
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_f4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdeleAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.RealMove
variable {D : D7}
theorem parts_inj_aux {F E A B : Type} [Field F] [AddCommGroup E] [Module F E] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (z : (A × B) ⊗[F] E)
    (h1 : TensorProduct.map (LinearMap.fst F A B) (LinearMap.id : E →ₗ[F] E) z = 0)
    (h2 : TensorProduct.map (LinearMap.snd F A B) (LinearMap.id : E →ₗ[F] E) z = 0) : z = 0 := by
  have key : ∀ w : (A × B) ⊗[F] E, TensorProduct.prodLeft F F A B E w =
      (TensorProduct.map (LinearMap.fst F A B) LinearMap.id w,
        TensorProduct.map (LinearMap.snd F A B) LinearMap.id w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]; rfl
    | tmul r e => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; rfl
  apply (TensorProduct.prodLeft F F A B E).injective
  rw [key, h1, h2, map_zero]; rfl

theorem star_sqd_aux (D : D7) : star D.host.sqrtMinusD = -D.host.sqrtMinusD := by
  haveI : IsCMField D.host.E := D.host.isCMField_hostE
  apply D.host.φ₀.injective
  have h := D.host.φ₀_mem
  simp only [Formalism.HC.HostRaw.cmType, Set.mem_setOf_eq] at h
  rw [map_neg]
  show D.host.φ₀ (IsCMField.complexConj D.host.E D.host.sqrtMinusD) = -(D.host.φ₀ D.host.sqrtMinusD)
  rw [IsCMField.complexEmbedding_complexConj]
  have h' : D.host.φ₀ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := h
  rw [h']
  simp [Complex.conj_ofReal]


theorem cover_aux (D : D7) (w : InfinitePlace D.host.F) :
    ∃ τ : D.what₂.Tau, ∀ c : D.host.F, w c = ‖tauE D τ (algebraMap D.host.F D.host.E c)‖ := by
  haveI : IsCMField D.host.E := D.host.isCMField_hostE
  haveI : FiniteDimensional D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ D.host.F D.host.E
  haveI : Algebra.IsAlgebraic D.host.F D.host.E := Algebra.IsAlgebraic.of_finite _ _
  haveI : IsGalois ℚ D.host.E := D.host.galois
  obtain ⟨W, hW⟩ := InfinitePlace.comap_surjective (k := D.host.F) (K := D.host.E) w
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) D.host.φ₀ W.embedding
    (RingHom.ext_rat _ _)
  have hWc : ∀ c : D.host.F, w c = ‖W.embedding (algebraMap D.host.F D.host.E c)‖ := by
    intro c; rw [← hW, InfinitePlace.comap_apply, InfinitePlace.norm_embedding_eq]
  set g := D.host.gal σ.symm with hgdef
  have hemb : ∀ h : _, D.host.emb h = D.host.φ₀.comp (D.host.gal.symm h : D.host.E →+* D.host.E) :=
    fun h => rfl
  by_cases hg : g.1.2 = 1
  · refine ⟨D.eTau.symm ⟨g, hg⟩, fun c => ?_⟩
    rw [hWc]
    show _ = ‖D.host.emb (D.eTau (D.eTau.symm ⟨g, hg⟩)).1 _‖
    rw [Equiv.apply_symm_apply]
    show _ = ‖D.host.φ₀ (D.host.gal.symm g (algebraMap D.host.F D.host.E c))‖
    rw [hgdef, MulEquiv.symm_apply_apply, ← hσ]
    rfl
  · set cc : D.host.E ≃ₐ[ℚ] D.host.E := (IsCMField.complexConj D.host.E).restrictScalars ℚ
    have hcc : (D.host.gal cc).1.2 = -1 := by
      have h1 := D.host.gal_sqd cc
      have h2 : cc D.host.sqd = -D.host.sqd := star_sqd_aux D
      rw [h2] at h1
      have hs : D.host.sqd ≠ 0 := by
        intro h0
        have := D.host.sqd_sq
        rw [h0] at this
        have hd : (D.host.d : D.host.E) ≠ 0 := by exact_mod_cast D.host.hyp.2.1.ne_zero
        apply hd; linear_combination this
      have h3 : (((D.host.gal cc).1.2 : ℤˣ) : ℤ) = -1 := by
        have : (((((D.host.gal cc).1.2 : ℤˣ) : ℤ) : D.host.E) + 1) * D.host.sqd = 0 := by
          linear_combination -h1
        have h4 := (mul_eq_zero.1 this).resolve_right hs
        exact_mod_cast (eq_neg_of_add_eq_zero_left h4)
      exact Units.ext h3
    have hg' : (D.host.gal (cc * σ.symm)).1.2 = 1 := by
      rw [map_mul]
      show (D.host.gal cc).1.2 * g.1.2 = 1
      rcases Int.units_eq_one_or g.1.2 with h | h
      · exact absurd h hg
      · rw [hcc, h]; rfl
    refine ⟨D.eTau.symm ⟨D.host.gal (cc * σ.symm), hg'⟩, fun c => ?_⟩
    rw [hWc]
    show _ = ‖D.host.emb (D.eTau (D.eTau.symm ⟨D.host.gal (cc * σ.symm), hg'⟩)).1 _‖
    rw [Equiv.apply_symm_apply]
    show _ = ‖D.host.φ₀ (D.host.gal.symm (D.host.gal (cc * σ.symm)) (algebraMap D.host.F D.host.E c))‖
    rw [MulEquiv.symm_apply_apply, ← hσ]
    show _ = ‖D.host.φ₀ (IsCMField.complexConj D.host.E (σ.symm (algebraMap D.host.F D.host.E c)))‖
    rw [IsCMField.complexEmbedding_complexConj, Complex.norm_conj]
    rfl

theorem inf_inj_aux (D : D7) (θ : InfFam D) (hθ : IsInfFam θ) (a : Ainf D.host.F)
    (h : ∀ τ, θ τ (a ⊗ₜ[D.host.F] (1 : D.host.E)) = 0) : a = 0 := by
  classical
  have : IsCMField D.host.E := D.host.isCMField_hostE
  by_contra ha
  obtain ⟨w, hw⟩ : ∃ w : InfinitePlace D.host.F, (a : InfiniteAdeleRing D.host.F) w ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact ha (funext hall)
  let e : InfiniteAdeleRing D.host.F := Pi.single w 1
  let u : InfiniteAdeleRing D.host.F := Pi.single w ((a : InfiniteAdeleRing D.host.F) w)⁻¹
  have hau : (a : InfiniteAdeleRing D.host.F) * u = e := by
    funext v
    show (a : InfiniteAdeleRing D.host.F) v * (Pi.single w ((a : InfiniteAdeleRing D.host.F) w)⁻¹ : InfiniteAdeleRing D.host.F) v =
      (Pi.single w 1 : InfiniteAdeleRing D.host.F) v
    by_cases hv : v = w
    · subst hv; simp [Pi.single_apply, hw]
    · simp [Pi.single_apply, hv]
  have he : ∀ τ, θ τ ((e : Ainf D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) = 0 := by
    intro τ
    rw [← hau]
    have : ((a * u : Ainf D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) =
        (a ⊗ₜ[D.host.F] (1 : D.host.E)) * ((u : Ainf D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [this, map_mul, h τ, zero_mul]
  set O : Set (Ainf D.host.F) := {x | ‖(x : InfiniteAdeleRing D.host.F) w - 1‖ < 1 / 2} ∩
    ⋂ τ, {x | ‖θ τ (x ⊗ₜ[D.host.F] (1 : D.host.E))‖ < 1 / 2} with hO
  have hOo : IsOpen O := by
    refine IsOpen.inter ?_ (isOpen_iInter_of_finite fun τ => ?_)
    · exact isOpen_lt (continuous_norm.comp ((continuous_apply w).sub continuous_const)) continuous_const
    · exact isOpen_lt (continuous_norm.comp (hθ τ).2) continuous_const
  have heO : (e : Ainf D.host.F) ∈ O := by
    refine ⟨?_, Set.mem_iInter.2 fun τ => ?_⟩
    · show ‖(Pi.single w 1 : InfiniteAdeleRing D.host.F) w - 1‖ < 1 / 2
      simp
    · show ‖θ τ ((e : Ainf D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E))‖ < 1 / 2
      rw [he τ]; simp
  obtain ⟨c, hc⟩ := (InfiniteAdeleRing.denseRange_algebraMap D.host.F).exists_mem_open hOo ⟨_, heO⟩
  obtain ⟨τ, hτ⟩ := cover_aux D w
  have h1 := hc.1
  have h2 := Set.mem_iInter.1 hc.2 τ
  simp only [Set.mem_setOf_eq] at h1 h2
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
    (hθ τ).1, ← hτ] at h2
  rw [InfiniteAdeleRing.algebraMap_apply] at h1
  have hn : ‖((c : D.host.F) : w.Completion)‖ = w c := by
    simpa using InfinitePlace.Completion.norm_coe (v := w) ((WithAbs.equiv w.1).symm c)
  have h3 := norm_sub_norm_le ((c : D.host.F) : w.Completion) 1
  rw [hn, norm_one] at h3
  have h4 := norm_le_norm_add_norm_sub' (1 : w.Completion) ((c : D.host.F) : w.Completion)
  rw [norm_one, hn] at h4
  have h5 : ‖(1 : w.Completion) - ((c : D.host.F) : w.Completion)‖ < 1 / 2 := by
    rw [norm_sub_rev]; exact h1
  linarith

theorem real_aux (D : D7) (θ : InfFam D) (hθ : IsInfFam θ) (τ : D.what₂.Tau) (a : Ainf D.host.F) :
    (θ τ (a ⊗ₜ[D.host.F] (1 : D.host.E))).im = 0 := by
  have : IsCMField D.host.E := D.host.isCMField_hostE
  have hc := (hθ τ).2
  have hcl : IsClosed {a : Ainf D.host.F | (θ τ (a ⊗ₜ[D.host.F] (1 : D.host.E))).im = 0} :=
    isClosed_eq (Complex.continuous_im.comp hc) continuous_const
  have hd := NumberField.InfiniteAdeleRing.denseRange_algebraMap D.host.F
  refine hd.induction_on (p := fun a => (θ τ (a ⊗ₜ[D.host.F] (1 : D.host.E))).im = 0) a hcl ?_
  intro c
  show (θ τ (algebraMap _ _ c ⊗ₜ[D.host.F] (1 : D.host.E))).im = 0
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, (hθ τ).1]
  have h1 : IsCMField.complexConj D.host.E (algebraMap D.host.F D.host.E c) = algebraMap D.host.F D.host.E c :=
    (IsCMField.complexConj_eq_self_iff D.host.E _).2 c.2
  have h2 := IsCMField.complexEmbedding_complexConj D.host.E (tauE D τ) (algebraMap D.host.F D.host.E c)
  rw [h1] at h2
  exact Complex.conj_eq_iff_im.1 h2.symm

theorem tau_sqd_aux (D : D7) (τ : D.what₂.Tau) :
    tauE D τ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := by
  have hg : (D.eTau τ).1.1.2 = 1 := (D.eTau τ).2
  show D.host.φ₀ (D.host.sigmaOf (D.eTau τ).1 D.host.sqd) = _
  rw [D.host.gal_sqd]
  simp only [Formalism.BasicNotions.Host.sigmaOf, MulEquiv.apply_symm_apply, hg, Units.val_one,
    Int.cast_one, one_mul]
  exact D.host.φ₀_mem

theorem ten_inj_aux (D : D7) (θ : InfFam D) (hθ : IsInfFam θ) (z : Ainf D.host.F ⊗[D.host.F] D.host.E)
    (h : ∀ τ, θ τ z = 0) : z = 0 := by
  have : IsCMField D.host.E := D.host.isCMField_hostE
  have hsd : D.host.sqd ≠ 0 := by
    intro h0
    have := D.host.sqd_sq
    rw [h0] at this
    have hd : (D.host.d : D.host.E) ≠ 0 := by exact_mod_cast D.host.hyp.2.1.ne_zero
    apply hd; linear_combination this
  have hli : LinearIndependent D.host.F ![(1 : D.host.E), D.host.sqd] := by
    rw [LinearIndependent.pair_iff]
    intro α β hab
    by_cases hβ : β = 0
    · subst hβ
      simp only [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right one_ne_zero, rfl⟩
    · exfalso
      have hs' : D.host.sqd = algebraMap D.host.F D.host.E (-(α / β)) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hab
        have hb : algebraMap D.host.F D.host.E β ≠ 0 := by
          rw [Ne, map_eq_zero_iff _ (algebraMap D.host.F D.host.E).injective]; exact hβ
        rw [map_neg, map_div₀]
        field_simp
        linear_combination hab
      have hfix : IsCMField.complexConj D.host.E D.host.sqd = D.host.sqd := by
        rw [hs']
        exact (IsCMField.complexConj_eq_self_iff D.host.E _).2 (-(α / β)).2
      have hst : star D.host.sqd = -D.host.sqd := star_sqd_aux D
      have : D.host.sqd = -D.host.sqd := hfix.symm.trans hst
      apply hsd; linear_combination this / 2
  have hcard : Fintype.card (Fin 2) = Module.finrank D.host.F D.host.E := by
    rw [Fintype.card_fin, (IsCMField.isQuadraticExtension (K := D.host.E)).finrank_eq_two']
  let bas := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb0 : bas 0 = 1 := by simp [bas]
  have hb1 : bas 1 = D.host.sqd := by simp [bas]
  have hz := (Algebra.TensorProduct.basis (Ainf D.host.F) bas).sum_repr z
  rw [Fin.sum_univ_two, Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.basis_apply, hb0, hb1,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hz
  set r0 := (Algebra.TensorProduct.basis (Ainf D.host.F) bas).repr z 0
  set r1 := (Algebra.TensorProduct.basis (Ainf D.host.F) bas).repr z 1
  have hsplit : ∀ τ (b : Ainf D.host.F) (e : D.host.E), θ τ (b ⊗ₜ e) = θ τ (b ⊗ₜ 1) * tauE D τ e := by
    intro τ b e; rw [← (hθ τ).1, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hdpos : 0 < Real.sqrt D.host.d := Real.sqrt_pos.2 (by exact_mod_cast D.host.hyp.2.1.pos)
  have hboth : ∀ τ, θ τ (r0 ⊗ₜ 1) = 0 ∧ θ τ (r1 ⊗ₜ 1) = 0 := by
    intro τ
    have h0 := h τ
    rw [← hz, map_add, hsplit τ r1 D.host.sqd] at h0
    have ht : tauE D τ D.host.sqd = Complex.I * (Real.sqrt D.host.d : ℂ) := tau_sqd_aux D τ
    rw [ht] at h0
    have i0 := real_aux D θ hθ τ r0
    have i1 := real_aux D θ hθ τ r1
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, i0, i1] at hre him
    have e1 : (θ τ (r1 ⊗ₜ 1)).re = 0 := by
      have : (θ τ (r1 ⊗ₜ 1)).re * Real.sqrt D.host.d = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hdpos.ne'
    have e0 : (θ τ (r0 ⊗ₜ 1)).re = 0 := by nlinarith
    exact ⟨Complex.ext e0 i0, Complex.ext e1 i1⟩
  have h0 := inf_inj_aux D θ hθ r0 fun τ => (hboth τ).1
  have h1 := inf_inj_aux D θ hθ r1 fun τ => (hboth τ).2
  rw [← hz, h0, h1, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
theorem solution {θ : InfFam D} (hθ : IsInfFam θ) {x y : AE D} (h1 : finPart D x = finPart D y)
    (h2 : ∀ τ, θ τ (infPart D x) = θ τ (infPart D y)) : x = y := by
  refine sub_eq_zero.1 (parts_inj_aux (A := Ainf D.host.F) (B := Af D.host.F) _
    (show infPart D (x - y) = 0 from ten_inj_aux D θ hθ _ fun τ => by rw [map_sub, map_sub, h2, sub_self])
    (show finPart D (x - y) = 0 by rw [map_sub, h1, sub_self]))

