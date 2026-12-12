-- Prove2me | solution 1 for GlobalTheory.CongStdLoc.key_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:21:14.633826+00:00
-- url     : https://prove2.me/submissions/b45a06f5-408a-4096-8f3d-df2f9e167224

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_33.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizedLatticeEqOfAdelicMatricesAgreeAtPlace
import Definitions.hex_11.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceMoveRationalFrame
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeFramesRightTranslateDifferIntegralGL
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_b2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumJetsTranslate
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Theorems.hex_95.hex_9a.Thm_GlobalTheory_CongStdLoc_iA_smul_incl
import Theorems.hex_5f.hex_74.Thm_GlobalTheory_CongStdLoc_mvL_mulVec_mem_iff
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_ef.hex_00.Thm_GlobalTheory_LatAway_mem_latAd_iff
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongStdLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {N : ℕ}
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
variable {P : HeightOneSpectrum (𝓞 E)} {L : Submodule (𝓞 E) (Fin N → E)}
namespace GlobalTheory.CongStdLoc
theorem _root_.solution (y : GL (Fin N) (E ⊗[F] 𝔸)) (R : GL (Fin N) E) (M : Submodule (𝓞 E) (Fin N → E))
    (h : Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (latAd y M) = mvL R (stdAt E N P)) (v : Fin N → E) :
    HP P M (((y⁻¹ * ratA F R : GL (Fin N) (E ⊗[F] 𝔸)) : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) *ᵥ
        fun i => iA F E (v i)) ↔ v ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Formalism.L2.Col.stdLat E N) := by
  have e : ∀ s : 𝓞 E, ((y⁻¹ : GL (Fin N) (E ⊗[F] 𝔸)) : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) *ᵥ
      (fun i => inclE 𝔸 ((s • ((R : Matrix (Fin N) (Fin N) E) *ᵥ v)) i)) =
      iA F E (algebraMap (𝓞 E) E s) • (((y⁻¹ * ratA F R : GL (Fin N) (E ⊗[F] 𝔸)) :
        Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) *ᵥ fun i => iA F E (v i)) := by
    intro s
    have h1 : (fun i => iA F E (((R : Matrix (Fin N) (Fin N) E) *ᵥ v) i)) =
        ((ratA F R : GL (Fin N) (E ⊗[F] 𝔸)) : Matrix (Fin N) (Fin N) (E ⊗[F] 𝔸)) *ᵥ fun i => iA F E (v i) := by
      funext i
      exact RingHom.map_mulVec _ _ _ i
    have h2 := iA_smul_incl (F := F) s ((R : Matrix (Fin N) (Fin N) E) *ᵥ v)
    change _ *ᵥ (fun i => iA F E ((s • ((R : Matrix (Fin N) (Fin N) E) *ᵥ v)) i)) = _
    rw [← h2, h1, Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
  have hv : v ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Formalism.L2.Col.stdLat E N) ↔
      (R : Matrix (Fin N) (Fin N) E) *ᵥ v ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (latAd y M) := by
    rw [h]
    exact (mvL_mulVec_mem_iff R _ v).symm
  rw [hv]
  show _ ↔ ∃ s ∈ P.asIdeal.primeCompl, s • ((R : Matrix (Fin N) (Fin N) E) *ᵥ v) ∈ latAd y M
  constructor
  · rintro ⟨s, hs, hm⟩
    refine ⟨s, hs, ?_⟩
    rw [GlobalTheory.LatAway.mem_latAd_iff, e]
    exact hm
  · rintro ⟨s, hs, hm⟩
    refine ⟨s, hs, ?_⟩
    rw [GlobalTheory.LatAway.mem_latAd_iff, e] at hm
    exact hm
end GlobalTheory.CongStdLoc
