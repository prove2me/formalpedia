-- Prove2me | solution 1 for GlobalTheory.T.constant_multiplier_mirabolic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:18:29.075271+00:00
-- url     : https://prove2.me/submissions/80f36231-0d92-4010-b358-91b859de1235

import Mathlib
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_84.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolicStatement
import Theorems.hex_77.hex_93.Thm_GlobalTheory_CompanionTheory_CMMirror_bdet_tInv
import Theorems.hex_7b.hex_fb.Thm_GlobalTheory_CompanionTheory_CMMirror_comap_map
import Theorems.hex_ff.hex_37.Thm_GlobalTheory_CompanionTheory_CMMirror_comap_tInv
import Theorems.hex_c9.hex_1d.Thm_GlobalTheory_CompanionTheory_CMMirror_cont_mp
import Theorems.hex_24.hex_16.Thm_GlobalTheory_CompanionTheory_CMMirror_cont_tInv
import Theorems.hex_c5.hex_bf.Thm_GlobalTheory_CompanionTheory_CMMirror_diag_one
import Theorems.hex_df.hex_31.Thm_GlobalTheory_CompanionTheory_CMMirror_htGL_univ
import Theorems.hex_d0.hex_4a.Thm_GlobalTheory_CompanionTheory_CMMirror_htGL_val
import Theorems.hex_e7.hex_d8.Thm_GlobalTheory_CompanionTheory_CMMirror_ht_mirror
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_CompanionTheory_CMMirror_isHt_inv
import Theorems.hex_cb.hex_5f.Thm_GlobalTheory_CompanionTheory_CMMirror_isHt_neg
import Theorems.hex_9b.hex_d7.Thm_GlobalTheory_CompanionTheory_CMMirror_isHt_sub
import Theorems.hex_9f.hex_c7.Thm_GlobalTheory_CompanionTheory_CMMirror_lg_bdet
import Theorems.hex_c9.hex_56.Thm_GlobalTheory_CompanionTheory_CMMirror_lg_det
import Theorems.hex_c3.hex_dd.Thm_GlobalTheory_CompanionTheory_CMMirror_map_i
import Theorems.hex_e6.hex_5d.Thm_GlobalTheory_CompanionTheory_CMMirror_map_mem_kGL
import Theorems.hex_e1.hex_67.Thm_GlobalTheory_CompanionTheory_CMMirror_map_mem_stab
import Theorems.hex_c5.hex_79.Thm_GlobalTheory_CompanionTheory_CMMirror_one_toIdele
import Theorems.hex_25.hex_70.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_map
import Theorems.hex_04.hex_4a.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_mem_kGL
import Theorems.hex_a8.hex_c6.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_tInv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem mirData_map (hc : Continuous (eqv F E))
    (hi : ∀ x : E, eqv F E (inclR (F := F) (AF F) x) = algebraMap E 𝔸[E] x) (σ : E →ₐ[F] E) (χ : Chr F E)
    (hG : (adCM σ χ).Good) (hB : BdetLaw) (hE : ExtLaw) (hP : ParLaw) [T2Space (GL ι (AE F E))]
    (two : 2 ≤ Fintype.card ι) (i₀ i₁ : ι) :
    MirData (mpp F E ι) ((adCM σ χ).ratGL ι) ((adCM σ χ).kGL ι) i₀ i₁ 1 1 1 ((adCM σ χ).htGL {i₀})
      (fun g => (adCM σ χ).htGL {i₁}ᶜ g - (adCM σ χ).htGL Set.univ g) ((adCM σ χ).htGL Set.univ) := by
  have hP0 := fun s : Set ι => (hP E (AE F E) (adCM σ χ) hG ι 1 s).1
  have hL := hG.toGoodL
  have htop : IsHt ((adCM σ χ).ratGL ι) ((adCM σ χ).kGL ι) ⊤ ((adCM σ χ).htGL Set.univ) := by
    have h := hP0 Set.univ
    rw [h.2.2.2.2] at h
    exact h.2.2.2.1
  refine
    { two := two
      sq := mul_one 1
      cont := cont_mp hc
      cpt := hL.kcpt ι
      piK := fun κ hκ => ⟨mpp F E ι κ, map_mem_kGL σ χ κ hκ, by rw [diag_one, mul_one, one_mul]⟩
      piΓ := ?_
      trans := ?_
      par := by rw [comap_map]; exact (hP0 _).1
      par' := by rw [comap_map]; exact (hP0 _).1
      ht := by rw [comap_map]; exact (hP0 _).2.2.2.1
      ht' := by rw [comap_map]; exact isHt_sub (hP0 _).2.2.2.1 htop
      htl := htop
      val := fun p hp => ⟨(one_toIdele _).symm, by
        rw [htGL_val _ hL hB hE _ p ((map_mem_stab _ p _).1 hp), lg_bdet σ χ]⟩
      val' := fun p hp => ⟨(one_toIdele _).symm,
        (ht_mirror _ hL hB hE i₁ p ((map_mem_stab _ p _).1 hp)).trans (by rw [lg_bdet σ χ])⟩
      vall := fun g => by rw [htGL_univ _ hL hB hE, lg_det σ χ] }
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, (map_i σ χ hi x).symm⟩
  · rintro s - g ⟨x, rfl⟩
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    rw [map_i σ χ hi, mul_inv_cancel]
    exact one_mem _
end Main
end GlobalTheory.CompanionTheory.CMMirror
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem mirData_tInv (hc : Continuous (eqv F E))
    (hi : ∀ x : E, eqv F E (inclR (F := F) (AF F) x) = algebraMap E 𝔸[E] x) (σ : E →ₐ[F] E) (χ : Chr F E)
    (hG : (adCM σ χ).Good) (hB : BdetLaw) (hE : ExtLaw) (hP : ParLaw) [T2Space (GL ι (AE F E))]
    (two : 2 ≤ Fintype.card ι) (i₀ i₁ : ι) :
    MirData (tInv.comp (mpp F E ι)) ((adCM σ χ).ratGL ι) ((adCM σ χ).kGL ι) i₁ i₀ 1 1 1
      (fun g => (adCM σ χ).htGL {i₁}ᶜ g - (adCM σ χ).htGL Set.univ g) ((adCM σ χ).htGL {i₀})
      (fun g => - (adCM σ χ).htGL Set.univ g) := by
  have hP0 := fun s : Set ι => (hP E (AE F E) (adCM σ χ) hG ι 1 s).1
  have hL := hG.toGoodL
  have htop : IsHt ((adCM σ χ).ratGL ι) ((adCM σ χ).kGL ι) ⊤ ((adCM σ χ).htGL Set.univ) := by
    have h := hP0 Set.univ
    rw [h.2.2.2.2] at h
    exact h.2.2.2.1
  have hη : IsHt ((adCM σ χ).ratGL ι) ((adCM σ χ).kGL ι) (stab (AE F E) ({i₁}ᶜ : Set ι))
      (fun g => (adCM σ χ).htGL {i₁}ᶜ g - (adCM σ χ).htGL Set.univ g) := isHt_sub (hP0 _).2.2.2.1 htop
  have hη' := (hP0 {i₀}).2.2.2.1
  have htp : ∀ p : GL ι (AE F E), (tInv.comp (mpp F E ι)) p = mpp F E ι (tInv p) := fun p => tInv_map _ p
  have hmem : ∀ (s : Set ι) (p : GL ι (AE F E)), (tInv.comp (mpp F E ι)) p ∈ stab 𝔸[E] s → p ∈ stab (AE F E) sᶜ :=
    fun s p hp => by
      have : p ∈ (stab 𝔸[E] s).comap (tInv.comp (mpp F E ι)) := hp
      rwa [comap_tInv] at this
  have hr : ∀ x : GL ι E, (tInv.comp (mpp F E ι)) (Matrix.GeneralLinearGroup.map (adCM σ χ).i x) =
      Matrix.GeneralLinearGroup.map (adStd E).i (tInv x) := fun x => by
    rw [htp, ← tInv_map, map_i σ χ hi]
    exact tInv_map _ _
  refine
    { two := two
      sq := mul_one 1
      cont := cont_tInv.comp (cont_mp hc)
      cpt := hL.kcpt ι
      piK := fun κ hκ => ⟨tInv (mpp F E ι κ), tInv_mem_kGL _ _ (map_mem_kGL σ χ κ hκ), by
        rw [diag_one, mul_one, one_mul]; rfl⟩
      piΓ := ?_
      trans := ?_
      par := by rw [comap_tInv]; exact (hP0 _).1
      par' := by rw [comap_tInv, compl_compl]; exact (hP0 _).1
      ht := by rw [comap_tInv]; exact hη
      ht' := by rw [comap_tInv, compl_compl]; exact hη'
      htl := isHt_neg htop
      val := ?_
      val' := ?_
      vall := ?_ }
  · rintro _ ⟨x, rfl⟩
    exact ⟨tInv x, (hr x).symm⟩
  · rintro s - g ⟨x, rfl⟩
    refine ⟨_, ⟨tInv x, rfl⟩, ?_⟩
    rw [hr, tInv_tInv, mul_inv_cancel]
    exact one_mem _
  · intro p hp
    have hp' := hmem _ p hp
    refine ⟨(one_toIdele _).symm, ?_⟩
    rw [htp, lg_bdet σ χ, bdet_tInv]
    have h1 := ht_mirror _ hL hB hE i₁ p⁻¹ (inv_mem hp')
    have h2 := isHt_inv hη p hp'
    linarith
  · intro p hp
    have hp' := hmem _ p hp
    rw [compl_compl] at hp'
    refine ⟨(one_toIdele _).symm, ?_⟩
    rw [htp, lg_bdet σ χ, bdet_tInv, ← htGL_val _ hL hB hE _ p⁻¹ (inv_mem hp'), isHt_inv hη' p hp', neg_neg]
  · intro g
    have hb := fun x : GL ι (AE F E) => (hB E (AE F E) (adCM σ χ) hL ι Set.univ).2.2.2.2.2 x
    rw [htp, lg_det σ χ, ← hb, bdet_tInv, hb, ← htGL_univ _ hL hB hE, isHt_inv htop g (Subgroup.mem_top g)]
end Main
end GlobalTheory.CompanionTheory.CMMirror
end
end
section
noncomputable section
namespace GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type} [Fintype ι] [DecidableEq ι]
theorem cmMir : Dict → CMGood → GrpTop → BdetLaw → ExtLaw → ParLaw → MirGen → CMMir := by
  intro hD hCM hT hB hE hP hM F E _ _ _ _ _ σ χ c h1 h2 h3 h4 ι _ _ i₀ i₁ two
  have hG := hCM F E σ χ c h1 h2 h3 h4
  obtain ⟨hc, -, hi, -, -⟩ := hD F E
  obtain ⟨t2, lc, sc, -⟩ := hT E (AE F E) (adCM σ χ) hG ι 1
  have hK := hG.toGoodL.kcpt ι
  have hm := mirData_map hc hi σ χ hG hB hE hP two i₀ i₁
  have ht := mirData_tInv hc hi σ χ hG hB hE hP two i₀ i₁
  refine ⟨?_, ?_, ?_⟩
  · intro W _ _ _ ρ hρ
    have h := ((hM (GL ι (AE F E)) W ((adCM σ χ).kGL ι) ρ hK hρ E ι _ _ i₀ i₁ 1 1 1 _ _ _ sc hm).2 rfl rfl).1
    rwa [comap_map, comap_map] at h
  · intro W _ _ _ ρ hρ
    have h := (hM (GL ι (AE F E)) W ((adCM σ χ).kGL ι) ρ hK hρ E ι _ _ i₁ i₀ 1 1 1 _ _ _ sc ht).1
    rw [comap_tInv, comap_tInv, compl_compl] at h
    convert h using 2
    ring
  · intro W _ _ _ ρ hρ
    have h := ((hM (GL ι (AE F E)) W ((adCM σ χ).kGL ι) ρ hK hρ E ι _ _ i₀ i₁ 1 1 1 _ _ _ sc hm).2 rfl rfl).2
    rwa [comap_map, comap_map] at h
end Main
end GlobalTheory.CompanionTheory.CMMirror
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : PositivityTheory.RgEis.Dict → PositivityTheory.RgEis.CMGood → PositivityTheory.RgEis.GrpTop → PositivityTheory.RgEis.BdetLaw → PositivityTheory.RgEis.ExtLaw → PositivityTheory.RgEis.ParLaw → PositivityTheory.RgEis.MirGen → PositivityTheory.RgEis.CMMir := by
  first | exact @GlobalTheory.CompanionTheory.CMMirror.cmMir | exact GlobalTheory.CompanionTheory.CMMirror.cmMir | (intros; apply GlobalTheory.CompanionTheory.CMMirror.cmMir <;> assumption)
