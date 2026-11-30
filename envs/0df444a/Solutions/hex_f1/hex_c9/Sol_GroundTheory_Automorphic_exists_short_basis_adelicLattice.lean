-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_short_basis_adelicLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:35:01.63908+00:00
-- url     : https://prove2.me/submissions/da87b8e2-c504-48f7-af9e-a8bf9d3a4341

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a2.hex_dd.Thm_GroundTheory_Automorphic_coe_diagonalGL
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_46.hex_d2.Thm_GroundTheory_Automorphic_exists_int_smul_mem_adelicLattice
import Theorems.hex_76.hex_b7.Thm_GroundTheory_Automorphic_exists_short_basis_gram
import Theorems.hex_45.hex_f3.Thm_GroundTheory_Automorphic_hermTraceBilin_apply
import Theorems.hex_95.hex_a9.Thm_GroundTheory_Automorphic_isIntegral_vecCoords_ofRatCoords_single
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_83.hex_b2.Thm_GroundTheory_Automorphic_ratCoords_intSmul
import Theorems.hex_d7.hex_95.Thm_GroundTheory_Automorphic_ratCoords_ofRatCoords
import Theorems.hex_27.hex_37.Thm_GroundTheory_Automorphic_ratEmb_gram
import Theorems.hex_82.hex_8b.Thm_GroundTheory_Automorphic_ratForm_ratSmul_left
import Theorems.hex_0f.hex_f2.Thm_GroundTheory_Automorphic_ratForm_ratSmul_right
import Theorems.hex_cd.hex_f4.Thm_GroundTheory_Automorphic_ratForm_self_pos
import Theorems.hex_b5.hex_41.Thm_GroundTheory_Automorphic_ratGram_posDef
import Theorems.hex_f1.hex_e5.Thm_GroundTheory_Automorphic_ratGram_transpose
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagonalGL
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.hermTraceBilin_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
namespace GroundTheory.Automorphic
theorem _root_.solution (hreal : ∀ w : InfinitePlace K, w.IsReal)
    (hHerm : IsHermitianFor (conjHom K E) H) {θ : K}
    (hθ : ∀ (w : InfinitePlace K) (hw : w.IsReal) (v : ι × κ → ℝ), v ≠ 0 →
      0 < ∑ a, ∑ c, v a * v c * embedding_of_isReal hw (θ * traceGram H b a c))
    {c₀ : ℤ} (hc₀ : c₀ ≠ 0)
    (hQint : ∀ (g : unitaryPoints K E H (FinAdele K)) (x y : ι → K ⊗[K] E),
      x ∈ adelicLattice b H g → y ∈ adelicLattice b H g → ∃ n : ℤ, (c₀ : ℚ) * ratForm H θ x y = n)
    {m : ℤ} (hm0 : m ≠ 0)
    (hdual : ∀ (g : unitaryPoints K E H (FinAdele K)) (v : ι → K ⊗[K] E),
      (∀ x ∈ adelicLattice b H g, ∃ n : ℤ, ratForm H θ v x = n) → (m : K) • v ∈ adelicLattice b H g)
    (g : unitaryPoints K E H (FinAdele K)) :
    ∃ x : Fin (Fintype.card ((ι × κ) × IntBasisIdx K)) → ι → K ⊗[K] E,
      (∀ i, x i ∈ adelicLattice b H g) ∧ LinearIndependent ℝ (fun i => ratEmb b (x i)) ∧
      ∀ i, (ratForm H θ (x i) (x i) : ℝ) ≤ shortBasisBound (Fintype.card ((ι × κ) × IntBasisIdx K))
        (Real.sqrt (1 / (|(c₀ : ℝ)| * (m : ℝ) ^ 2))) ^ 2 := by
  classical
  set G := (ratGram H b θ).map (Rat.cast : ℚ → ℝ) with hGdef
  have hGs : Gᵀ = G := by rw [hGdef, ← Matrix.transpose_map, ratGram_transpose hHerm]
  have hGpos := ratGram_posDef (b := b) hreal hθ
  set L : AddSubgroup ((ι × κ) × IntBasisIdx K → ℝ) := (adelicLattice b H g).map (ratEmbHom b)
  have hgram : ∀ x y, ratEmb b x ⬝ᵥ (G *ᵥ ratEmb b y) = (ratForm H θ x y : ℝ) := ratEmb_gram b H θ
  have memL : ∀ z, z ∈ L ↔ ∃ x ∈ adelicLattice b H g, ratEmb b x = z := fun z => Iff.rfl
  set μ := Real.sqrt (1 / (|(c₀ : ℝ)| * (m : ℝ) ^ 2)) with hμdef
  have hc₀r : (0 : ℝ) < |(c₀ : ℝ)| := abs_pos.2 (by exact_mod_cast hc₀)
  have hmr : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hμ : 0 < μ := Real.sqrt_pos.2 (by positivity)

  obtain ⟨r, hr0, hr⟩ := exists_int_smul_mem_adelicLattice (b := b) (H := H) g
  have hr0' : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
  have hsingle : ∀ j, (Pi.single j (r : ℝ) : (ι × κ) × IntBasisIdx K → ℝ) ∈ L := by
    intro j
    refine (memL _).2 ⟨(r : K) • ofRatCoords b (Pi.single j 1),
      hr _ (isIntegral_vecCoords_ofRatCoords_single b j), ?_⟩
    funext j'
    simp only [ratEmb, ratCoords_intSmul, ratCoords_ofRatCoords, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    split_ifs <;> simp
  have hLspan : Submodule.span ℝ (L : Set ((ι × κ) × IntBasisIdx K → ℝ)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ j, (v j / r) • (Pi.single j (r : ℝ) : (ι × κ) × IntBasisIdx K → ℝ) := by
      funext j'
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      field_simp
    rw [hv]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (hsingle j))

  have hcS : ∀ z ∈ L, (c₀ : ℝ) • z ∈ {y : (ι × κ) × IntBasisIdx K → ℝ |
      ∀ x ∈ L, ∃ n : ℤ, y ⬝ᵥ (G *ᵥ x) = n} := by
    intro z hz x hx
    obtain ⟨x', hx', rfl⟩ := (memL z).1 hz
    obtain ⟨x'', hx'', rfl⟩ := (memL x).1 hx
    obtain ⟨n, hn⟩ := hQint g x' x'' hx' hx''
    refine ⟨n, ?_⟩
    rw [smul_dotProduct, hgram, smul_eq_mul]
    exact_mod_cast hn
  have hDspan : Submodule.span ℝ {y : (ι × κ) × IntBasisIdx K → ℝ |
      ∀ x ∈ L, ∃ n : ℤ, y ⬝ᵥ (G *ᵥ x) = n} = ⊤ := by
    rw [eq_top_iff, ← hLspan, Submodule.span_le]
    intro z hz
    have hz' : z = (c₀ : ℝ)⁻¹ • ((c₀ : ℝ) • z) := by
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc₀), one_smul]
    rw [hz']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hcS z hz))

  have hdet : IsUnit (ratGram H b θ).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hvr : (fun j => (v j : ℝ)) ≠ 0 := by
      intro h
      apply hv0
      funext j
      simpa using congrFun h j
    have := hGpos _ hvr
    have hmv : G *ᵥ (fun j => (v j : ℝ)) = 0 := by
      funext j
      have h := congrFun hv j
      simp only [mulVec, dotProduct, Pi.zero_apply] at h
      simp only [hGdef, mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      exact_mod_cast h
    rw [hmv, dotProduct_zero] at this
    exact lt_irrefl _ this
  have hmin : ∀ y : (ι × κ) × IntBasisIdx K → ℝ, (∀ x ∈ L, ∃ n : ℤ, y ⬝ᵥ (G *ᵥ x) = n) → y ≠ 0 →
      μ ^ 2 ≤ y ⬝ᵥ (G *ᵥ y) := by
    intro y hy hy0
    have hGy : ∀ j, ∃ q : ℚ, (G *ᵥ y) j = q := by
      intro j
      obtain ⟨n, hn⟩ := hy _ (hsingle j)
      refine ⟨n / r, ?_⟩
      have h1 : y ⬝ᵥ (G *ᵥ Pi.single j (r : ℝ)) = (G *ᵥ y) j * r := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hGs, dotProduct_comm]
        simp [dotProduct, Pi.single_apply]
        ring
      push_cast
      rw [eq_div_iff hr0', ← h1, hn]
    choose zq hzq using hGy
    set yq := (ratGram H b θ)⁻¹ *ᵥ zq
    have hyq : y = fun j => (yq j : ℝ) := by
      have h1 : G *ᵥ (fun j => (yq j : ℝ)) = fun j => (zq j : ℝ) := by
        have hz : ratGram H b θ *ᵥ yq = zq := by
          rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
        funext j
        have h := congrFun hz j
        simp only [mulVec, dotProduct] at h
        simp only [hGdef, mulVec, dotProduct, Matrix.map_apply]
        rw [← h]
        push_cast
        rfl
      by_contra hne
      have hd : y - (fun j => (yq j : ℝ)) ≠ 0 := sub_ne_zero.2 hne
      have := hGpos _ hd
      rw [mulVec_sub, h1, show G *ᵥ y = fun j => (zq j : ℝ) from funext hzq, sub_self,
        dotProduct_zero] at this
      exact lt_irrefl _ this
    set v := ofRatCoords b yq
    have hv : ratEmb b v = y := by
      rw [hyq]
      funext j
      simp [ratEmb, v, ratCoords_ofRatCoords]
    have hvint : ∀ x ∈ adelicLattice b H g, ∃ n : ℤ, ratForm H θ v x = n := by
      intro x hx
      obtain ⟨n, hn⟩ := hy (ratEmb b x) ((memL _).2 ⟨x, hx, rfl⟩)
      refine ⟨n, ?_⟩
      rw [← hv, hgram] at hn
      exact_mod_cast hn
    have hmv := hdual g v hvint
    have hv0 : v ≠ 0 := by
      rintro h
      apply hy0
      rw [← hv, h]
      funext j
      simp [ratEmb, ratCoords_zero]
    have hmv0 : (m : K) • v ≠ 0 := smul_ne_zero (by exact_mod_cast hm0) hv0
    have hpos := ratForm_self_pos b hreal hθ hmv0
    obtain ⟨n, hn⟩ := hQint g _ _ hmv hmv
    have hge : (1 : ℚ) ≤ |(c₀ : ℚ)| * ratForm H θ ((m : K) • v) ((m : K) • v) := by
      have hne : (c₀ : ℚ) * ratForm H θ ((m : K) • v) ((m : K) • v) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hc₀) hpos.ne'
      rw [hn] at hne
      have hn0 : n ≠ 0 := by exact_mod_cast hne
      have h1 : (1 : ℚ) ≤ |(n : ℚ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [← hn, abs_mul, abs_of_pos hpos] at h1
      exact h1
    have hQm : ratForm H θ ((m : K) • v) ((m : K) • v) = (m : ℚ) ^ 2 * ratForm H θ v v := by
      rw [show (m : K) = ((m : ℚ) : K) by norm_cast, ratForm_ratSmul_left, ratForm_ratSmul_right]
      ring
    rw [hQm] at hge
    have hge' : (1 : ℝ) ≤ |(c₀ : ℝ)| * ((m : ℝ) ^ 2 * (ratForm H θ v v : ℝ)) := by
      have := (Rat.cast_le (K := ℝ)).2 hge
      push_cast at this
      exact this
    rw [← hv, hgram, hμdef, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨e, hli, he⟩ := exists_short_basis_gram G hGs hGpos L μ hμ hLspan hDspan hmin
  choose x hx hxe using fun i => (memL (e i)).1 (he i).1
  refine ⟨x, hx, ?_, fun i => ?_⟩
  · have : (fun i => ratEmb b (x i)) = e := funext hxe
    rw [this]
    exact hli
  · rw [← hgram, hxe]
    exact (he i).2
end GroundTheory.Automorphic
