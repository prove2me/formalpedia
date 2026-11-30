-- Prove2me | solution 1 for GlobalTheory.LieCovol.domain_of_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:11:14.996481+00:00
-- url     : https://prove2.me/submissions/ed9602a0-b81b-47db-bcf1-c05817d4d823

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
import Theorems.hex_fb.hex_dc.Thm_GlobalTheory_LieCovol_exists_domain
import Theorems.hex_de.hex_fe.Thm_GlobalTheory_LieCovol_index_le
import Theorems.hex_ba.hex_71.Thm_GlobalTheory_LieCovol_exists_rows
import Theorems.hex_46.hex_1f.Thm_GlobalTheory_LieCovol_det_conjMat
import Theorems.hex_47.hex_5a.Thm_GlobalTheory_LieCovol_conjMat_mulVec
import Theorems.hex_a2.hex_d2.Thm_GlobalTheory_LieCovol_exists_lie
import Theorems.hex_b1.hex_5d.Thm_GlobalTheory_LieCovol_mem_lieU_iff
import Theorems.hex_75.hex_24.Thm_GlobalTheory_LieCovol_eqMat_injective
import Theorems.hex_c2.hex_a1.Thm_GlobalTheory_LieCovol_norm_det_eqMat_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}
section Cell
variable {Z U : Matrix (Fin N) (Fin N) K} {R : Finset (Fin N × Fin N)}
end Cell
private theorem bijective_mk_and_isTotallyComplex_of_unique_place [NumberField K] (ι : Type) [Fintype ι] (τ : ι → (K →+* ℂ))
    (hτ : ∀ w : InfinitePlace K, ∃! v, InfinitePlace.mk (τ v) = w)
    (hrk : finrank ℚ K = 2 * Fintype.card ι) :
    Function.Bijective (fun v => InfinitePlace.mk (τ v)) ∧ IsTotallyComplex K := by
  have hb : Function.Bijective (fun v => InfinitePlace.mk (τ v)) :=
    ⟨fun a b h => (hτ _).unique rfl h.symm, fun w => (hτ w).exists⟩
  refine ⟨hb, ?_⟩
  have hc := Fintype.card_of_bijective hb
  have h1 := InfinitePlace.card_add_two_mul_card_eq_rank K
  have h2 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  rw [← nrRealPlaces_eq_zero_iff]
  omega
private theorem eqMat_map_ringHom {A : Type} [CommRing A] (f : A →+* K) (Z : Matrix (Fin N) (Fin N) A)
    (T : Finset (Fin N × Fin N)) : (eqMat Z T).map f = eqMat (Z.map f) T := by
  ext a q
  have h := congrFun (congrFun (RingHom.map_adjugate f Z) q.1.2) a.1.2
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h
  simp only [eqMat, Matrix.map_apply, map_mul, h]
end GlobalTheory.LieCovol
end
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LieCovol
theorem _root_.solution [NumberField K] (ι : Type) [Fintype ι] (τ : ι → (K →+* ℂ)) {Z U : Matrix (Fin N) (Fin N) K}
    {R : Finset (Fin N × Fin N)} (B : ℝ) (Bv : ι → ℝ) (hτ : ∀ w : InfinitePlace K, ∃! v, InfinitePlace.mk (τ v) = w)
    (hrk : finrank ℚ K = 2 * Fintype.card ι) (hU : IsUpUni U) (hZ : EntIn ⊤ Z)
    (hBv : ∀ (t : ℕ) (I J : Fin t → Fin N) (v : ι), ‖τ v ((Z.submatrix I J).det)‖ ≤ Bv v)
    (hprod : ∏ v, max 1 (Bv v) ≤ B) (hR : ∀ q ∈ R, q.1 < q.2)
    (hc : ∀ x, x ∈ lieU Z ↔ ∀ i j, (i, j) ∉ R → (U * x * U⁻¹) i j = 0) (Λ : Submodule ℤ (ι → R → ℂ))
    (hΛ : ∀ c, c ∈ Λ ↔ ∃ x ∈ lieU Z, EntIn ⊤ x ∧ ∀ v (q : R), c v q = τ v ((U * x * U⁻¹) q.1.1 q.1.2)) :
    ∃ Ω : Set (ι → R → ℂ), MeasurableSet Ω ∧ IsAddFundamentalDomain Λ Ω volume ∧ volume Ω ≤
      ENNReal.ofReal ((|(discr K : ℝ)| ^ (1 / 2 : ℝ)) ^ (N ^ 2) *
        ((4 * (N : ℝ) ^ 2) ^ (Fintype.card ι) * B ^ 4) ^ (N ^ 2)) := by
  classical
  obtain ⟨hbij, hTC⟩ := bijective_mk_and_isTotallyComplex_of_unique_place ι τ hτ hrk
  choose FinalForm _ hZo using hZ
  set Z' : Matrix (Fin N) (Fin N) (𝓞 K) := Matrix.of FinalForm with hZ'
  have hZmap : Z'.map (algebraMap (𝓞 K) K) = Z := by
    ext i j; simp [Z', hZo]
  set S := coRoots R with hSdef
  have hinj := eqMat_injective hU hR hc
  obtain ⟨e, he⟩ := exists_rows _ hinj
  set Ao : Matrix S R (𝓞 K) := (eqMat Z' R).submatrix e id with hAodef
  set Do : Matrix S S (𝓞 K) := (eqMat Z' S).submatrix e id with hDodef
  have hAo : Ao.map (algebraMap (𝓞 K) K) = (eqMat Z R).submatrix e id := by
    rw [← hZmap, ← eqMat_map_ringHom]; rfl
  have hDo : Do.map (algebraMap (𝓞 K) K) = (eqMat Z S).submatrix e id := by
    rw [← hZmap, ← eqMat_map_ringHom]; rfl
  have hDdet : algebraMap (𝓞 K) K Do.det = ((eqMat Z S).submatrix e id).det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det hDo
  have hD : Do.det ≠ 0 := by
    intro h; apply he; rw [← hDdet, h, map_zero]
  obtain ⟨H, hH, hHi, hHle⟩ := index_le K R S Ao Do hD
  set M : ι → Matrix R R ℂ := fun v => (conjMat U R).map (τ v) with hMdef
  have hM : ∀ v, (M v).det = 1 := fun v => by
    rw [show M v = (τ v).mapMatrix (conjMat U R) from rfl, ← RingHom.map_det, det_conjMat hU, map_one]
  have hMinj : ∀ v (a b : R → ℂ), M v *ᵥ a = M v *ᵥ b → a = b := fun v a b h =>
    sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero (by rw [hM v]; exact one_ne_zero)
      (by rw [Matrix.mulVec_sub, h, sub_self]))
  have hMx : ∀ x : Matrix (Fin N) (Fin N) K, (∀ i j, (i, j) ∉ R → (U * x * U⁻¹) i j = 0) → ∀ v,
      M v *ᵥ (fun q : R => τ v ((U * x * U⁻¹) q.1.1 q.1.2)) = fun q : R => τ v (x q.1.1 q.1.2) := by
    intro x hsx v
    funext q
    have h := RingHom.map_mulVec (τ v) (conjMat U R) (fun q : R => (U * x * U⁻¹) q.1.1 q.1.2) q
    rw [conjMat_mulVec hU hsx] at h
    exact h.symm
  have hrows : ∀ x : Matrix (Fin N) (Fin N) K, x ∈ lieU Z →
      (eqMat Z R).submatrix e id *ᵥ (fun q : R => x q.1.1 q.1.2) +
        (eqMat Z S).submatrix e id *ᵥ (fun q : S => x q.1.1 q.1.2) = 0 := by
    intro x hx
    funext s
    exact congrFun ((mem_lieU_iff hR hx.1).1 hx) (e s)
  have hΛ' : ∀ c, c ∈ Λ ↔ ∃ y ∈ H, ∀ v, M v *ᵥ c v = fun q => τ v (y q) := by
    intro c
    rw [hΛ c]
    constructor
    · rintro ⟨x, hx, hxi, hcx⟩
      choose xo _ hxo using hxi
      have hsx := (hc x).1 hx
      refine ⟨fun q => xo q.1.1 q.1.2, ?_, ?_⟩
      · rw [hH]
        refine ⟨fun s => xo s.1.1 s.1.2, ?_⟩
        funext s
        apply RingOfIntegers.coe_injective
        have key := congrFun (hrows x hx) s
        have e1 := RingHom.map_mulVec (algebraMap (𝓞 K) K) Ao (fun q : R => xo q.1.1 q.1.2) s
        have e2 := RingHom.map_mulVec (algebraMap (𝓞 K) K) Do (fun q : S => xo q.1.1 q.1.2) s
        rw [hAo] at e1
        rw [hDo] at e2
        have e3 : (algebraMap (𝓞 K) K ∘ fun q : R => xo q.1.1 q.1.2) = fun q : R => x q.1.1 q.1.2 := by
          funext q; exact hxo _ _
        have e4 : (algebraMap (𝓞 K) K ∘ fun q : S => xo q.1.1 q.1.2) = fun q : S => x q.1.1 q.1.2 := by
          funext q; exact hxo _ _
        rw [e3] at e1
        rw [e4] at e2
        have : algebraMap (𝓞 K) K ((Ao *ᵥ fun q : R => xo q.1.1 q.1.2) s + (Do *ᵥ fun q : S => xo q.1.1 q.1.2) s) = 0 := by
          rw [map_add, e1, e2]; exact key
        simpa using this
      · intro v
        rw [show c v = fun q : R => τ v ((U * x * U⁻¹) q.1.1 q.1.2) from funext (hcx v), hMx x hsx v]
        funext q
        simp [hxo]
    · rintro ⟨y, hy, hMy⟩
      obtain ⟨z, hz⟩ := (hH y).1 hy
      obtain ⟨x, hsx, hxy⟩ := exists_lie hU (fun q : R => (y q : K))
      have hx : x ∈ lieU Z := (hc x).2 hsx
      have hxz : (fun q : S => x q.1.1 q.1.2) = fun q : S => (z q : K) := by
        have k1 := hrows x hx
        have k2 : (eqMat Z R).submatrix e id *ᵥ (fun q : R => (y q : K)) +
            (eqMat Z S).submatrix e id *ᵥ (fun q : S => (z q : K)) = 0 := by
          funext s
          have e1 := RingHom.map_mulVec (algebraMap (𝓞 K) K) Ao y s
          have e2 := RingHom.map_mulVec (algebraMap (𝓞 K) K) Do z s
          rw [hAo] at e1
          rw [hDo] at e2
          have := congrArg (algebraMap (𝓞 K) K) (congrFun hz s)
          rw [Pi.add_apply, map_add, e1, e2] at this
          exact this
        have hxR : (fun q : R => x q.1.1 q.1.2) = fun q : R => (y q : K) := funext hxy
        rw [hxR] at k1
        have k3 : (eqMat Z S).submatrix e id *ᵥ ((fun q : S => x q.1.1 q.1.2) - fun q : S => (z q : K)) = 0 := by
          rw [Matrix.mulVec_sub]
          have := k1.trans k2.symm
          rw [add_right_inj] at this
          rw [this, sub_self]
        exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero he k3)
      refine ⟨x, hx, ?_, ?_⟩
      · intro i j
        by_cases hij : j ≤ i
        · exact ⟨0, Submodule.mem_top, by simp [hx.1 i j hij]⟩
        · by_cases hR' : (i, j) ∈ R
          · exact ⟨y ⟨(i, j), hR'⟩, Submodule.mem_top, (hxy ⟨(i, j), hR'⟩).symm⟩
          · have hS : (i, j) ∈ S := by
              simp only [hSdef, coRoots, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨lt_of_not_ge hij, hR'⟩
            exact ⟨z ⟨(i, j), hS⟩, Submodule.mem_top, (congrFun hxz ⟨(i, j), hS⟩).symm⟩
      · intro v
        have h2 : M v *ᵥ c v = M v *ᵥ (fun q : R => τ v ((U * x * U⁻¹) q.1.1 q.1.2)) := by
          rw [hMy v, hMx x hsx v]
          funext q
          simp [hxy]
        exact congrFun (hMinj v _ _ h2)
  obtain ⟨Ω, hΩm, hΩf, hΩv⟩ := exists_domain K ι τ hτ R H hHi M hM Λ hΛ'
  refine ⟨Ω, hΩm, hΩf, hΩv.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hmult : ∀ w : InfinitePlace K, w.mult = 2 := fun w => InfinitePlace.mult_isComplex ⟨w, hTC.isComplex w⟩
  have hDK : ((Do.det : 𝓞 K) : K) = ((eqMat Z S).submatrix e id).det := hDdet
  have hSup : ∀ q ∈ S, q.1 < q.2 := fun q hq => (Finset.mem_filter.1 hq).2.1
  have hidx : (H.index : ℝ) ≤ ((4 * (N : ℝ) ^ 2) ^ Fintype.card ι * B ^ 4) ^ (N ^ 2) := by
    refine hHle.trans ?_
    have hp : ∏ w : InfinitePlace K, w ((Do.det : 𝓞 K) : K) ^ w.mult =
        ∏ v, ‖τ v (((eqMat Z S).submatrix e id).det)‖ ^ 2 := by
      refine (Fintype.prod_bijective _ hbij _ _ (fun v => ?_)).symm
      rw [hmult, hDK, InfinitePlace.apply]
    rw [hp]
    calc ∏ v, ‖τ v (((eqMat Z S).submatrix e id).det)‖ ^ 2
        ≤ ∏ v, (4 * (N : ℝ) ^ 2 * max 1 (Bv v) ^ 4) ^ N ^ 2 :=
          Finset.prod_le_prod (fun v _ => by positivity)
            (fun v _ => norm_det_eqMat_le (τ v) Z (Bv v) (fun t I J => hBv t I J v) S hSup e)
      _ = ((4 * (N : ℝ) ^ 2) ^ Fintype.card ι * (∏ v, max 1 (Bv v)) ^ 4) ^ N ^ 2 := by
          rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow, Finset.card_univ]
      _ ≤ ((4 * (N : ℝ) ^ 2) ^ Fintype.card ι * B ^ 4) ^ N ^ 2 := by
          have h0 : 0 ≤ ∏ v, max 1 (Bv v) := Finset.prod_nonneg (fun v _ => le_trans zero_le_one (le_max_left _ _))
          gcongr
  have hd1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have ha : (1 : ℝ) ≤ |(discr K : ℝ)| ^ (1 / 2 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
  have hcard : Fintype.card R ≤ N ^ 2 := by
    simpa [Fintype.card_coe, sq] using Finset.card_le_univ R
  have hpow : (|(discr K : ℝ)| ^ (1 / 2 : ℝ)) ^ Fintype.card R ≤ (|(discr K : ℝ)| ^ (1 / 2 : ℝ)) ^ (N ^ 2) :=
    pow_le_pow_right₀ ha hcard
  have hC : 0 ≤ ((4 * (N : ℝ) ^ 2) ^ Fintype.card ι * B ^ 4) ^ (N ^ 2) := le_trans (Nat.cast_nonneg _) hidx
  calc (H.index : ℝ) * (|(discr K : ℝ)| ^ (1 / 2 : ℝ)) ^ Fintype.card R
      ≤ ((4 * (N : ℝ) ^ 2) ^ Fintype.card ι * B ^ 4) ^ (N ^ 2) * (|(discr K : ℝ)| ^ (1 / 2 : ℝ)) ^ (N ^ 2) :=
        mul_le_mul hidx hpow (by positivity) hC
    _ = _ := mul_comm _ _
end GlobalTheory.LieCovol
