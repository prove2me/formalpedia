-- Prove2me | solution 1 for GlobalTheory.TypeStep.exists_typeVec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:18:17.166262+00:00
-- url     : https://prove2.me/submissions/a83abdf3-7a59-4422-b165-8681e504fb8a

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIsCompactParahoricGLCompletionStatement
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperTriangularGLMulDetInvStatement
import Definitions.hex_72.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMemStatement
import Definitions.hex_a2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTameStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_T_isOpen_isCompact_parahoric_GL_completion
import Theorems.hex_62.hex_62.Thm_GlobalTheory_T_parahoricCharacter_mul_of_tame
import Theorems.hex_cf.hex_d3.Thm_GlobalTheory_T_parahoricTypeRC_mul_inv_mem
import Theorems.hex_43.hex_22.Thm_GlobalTheory_TypeStep_bDA_one
import Theorems.hex_bd.hex_e6.Thm_GlobalTheory_TypeStep_bDD_one
import Theorems.hex_e6.hex_76.Thm_GlobalTheory_TypeStep_fvec_eq
import Theorems.hex_4f.hex_00.Thm_GlobalTheory_TypeStep_fvec_mem
import Theorems.hex_3d.hex_91.Thm_GlobalTheory_TypeStep_fvec_out
import Theorems.hex_43.hex_05.Thm_GlobalTheory_TypeStep_levA_val
import Theorems.hex_ca.hex_ec.Thm_GlobalTheory_TypeStep_levD_val
import Theorems.hex_9d.hex_39.Thm_GlobalTheory_TypeStep_lev_mem_GLint
import Theorems.hex_d1.hex_3a.Thm_GlobalTheory_TypeStep_norm_unitCharExtendedByZero_eq_one
import Theorems.hex_ec.hex_15.Thm_GlobalTheory_TypeStep_nrm_det_GLint
import Theorems.hex_a7.hex_f0.Thm_GlobalTheory_TypeStep_piP_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.TypeStep
variable {L : Type} [Field L] [NumberField L]
theorem solution (P : HeightOneSpectrum (𝓞 L)) (δ : (P.adicCompletion L)ˣ →* ℂˣ) (hδ : IsDel P δ)
    (nrm : AbsoluteValue (P.adicCompletion L) ℝ) (hn : IsNrm P nrm) (r c : ℕ)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : GL (Fin r) (P.adicCompletion L) × GL (Fin c) (P.adicCompletion L) →* (V ≃ₗᵢ[ℂ] V)) (v₀ : V) (hv : ‖v₀‖ = 1)
    (hfix₀ : ∀ k₁ ∈ GLint (OP P) r, ∀ k₂ ∈ GLint (OP P) c, ρ (k₁, k₂) v₀ = v₀) :
    ∃ f ∈ typeSp (OP P) (piP P : P.adicCompletion L) nrm δ r c ρ, ∃ U : Set (GL (Fin (r + c)) (P.adicCompletion L)),
      IsOpen U ∧ parJ (OP P) (piP P : P.adicCompletion L) r c ⊆ U ∧
      ∀ k ∈ GLint (OP P) (r + c), ‖f k‖ = U.indicator 1 k := by
  have hgrp := GlobalTheory.T.parahoricTypeRC_mul_inv_mem (P.adicCompletion L) (OP P) (piP P : P.adicCompletion L) (piP_mem P) r c
  have hlam := GlobalTheory.T.parahoricCharacter_mul_of_tame L P δ hδ r c
  have hfix : ∀ q : GL (Fin (r + c)) (P.adicCompletion L), q ∈ parJ (OP P) (piP P : P.adicCompletion L) r c →
      bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) (P.adicCompletion L)) = 0 →
      ρ (levA q, levD q) v₀ = v₀ ∧ chiP nrm δ q = lamJ δ q := by
    intro q hq h0
    obtain ⟨h1, h2⟩ := lev_mem_GLint h0 hq.1
    refine ⟨hfix₀ _ h1 _ h2, ?_⟩
    rw [chiP, lamJ, ← levA_val h0, ← levD_val h0, nrm_det_GLint hn h1, nrm_det_GLint hn h2]
    simp
  have hlam1 : lamJ δ (1 : GL (Fin (r + c)) (P.adicCompletion L)) = 1 := by
    rw [lamJ, bDD_one, det_one, chi0, dif_neg one_ne_zero]
    have : Units.mk0 (1 : P.adicCompletion L) one_ne_zero = 1 := Units.ext rfl
    rw [this, map_one, Units.val_one]
  refine ⟨fvec (OP P) (piP P : P.adicCompletion L) nrm δ ρ v₀, fvec_mem hgrp hlam hfix,
    PJset (OP P) (piP P : P.adicCompletion L) r c, ?_, fun k hk => ⟨1, bDA_one, k, hk, (one_mul k).symm⟩,
    fun k hk => ?_⟩
  · have ho := (GlobalTheory.T.isOpen_isCompact_parahoric_GL_completion L P r c).1
    have e : PJset (OP P) (piP P : P.adicCompletion L) r c = ⋃ p : {p : GL (Fin (r + c)) (P.adicCompletion L) //
        bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) (P.adicCompletion L)) = 0},
        (fun g => p.1 * g) '' parJ (OP P) (piP P : P.adicCompletion L) r c := by
      ext g
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨p, hp, k, hk, rfl⟩; exact ⟨⟨p, hp⟩, k, hk, rfl⟩
      · rintro ⟨⟨p, hp⟩, k, hk, rfl⟩; exact ⟨p, hp, k, hk, rfl⟩
    rw [e]
    exact isOpen_iUnion fun p => (Homeomorph.mulLeft p.1).isOpenMap _ ho
  · by_cases hg : k ∈ PJset (OP P) (piP P : P.adicCompletion L) r c
    · rw [Set.indicator_of_mem hg, Pi.one_apply]
      obtain ⟨p, hp, k₀, hk₀, rfl⟩ := hg
      rw [fvec_eq hgrp hlam hfix hp hk₀, norm_smul, LinearIsometryEquiv.norm_map, hv, mul_one, norm_mul]
      have hpK : p ∈ GLint (OP P) (r + c) := by
        have : p = p * k₀ * k₀⁻¹ := by simp
        rw [this]; exact mul_mem hk (inv_mem hk₀.1)
      obtain ⟨h1, h2⟩ := lev_mem_GLint hp hpK
      have hc : ‖chiP nrm δ p‖ = 1 := by
        rw [chiP, ← levA_val hp, ← levD_val hp, nrm_det_GLint hn h1, nrm_det_GLint hn h2]
        simp only [Real.one_rpow, mul_one, Complex.ofReal_one, one_mul]
        exact norm_unitCharExtendedByZero_eq_one hδ (levD p).det_ne_zero
      have hl : ‖lamJ δ k₀‖ = 1 := by
        have e := hlam _ _ hk₀ (hgrp _ _ hk₀ hk₀).2
        rw [mul_inv_cancel, hlam1] at e
        have hne : (bDD (k₀ : Matrix (Fin (r + c)) (Fin (r + c)) (P.adicCompletion L))).det ≠ 0 := by
          intro h0
          simp only [lamJ] at e
          rw [h0] at e
          simp [chi0] at e
        exact norm_unitCharExtendedByZero_eq_one hδ hne
      rw [hc, hl, mul_one]
    · rw [Set.indicator_of_notMem hg, fvec_out hgrp hg, norm_zero]
