-- Prove2me | solution 1 for PositivityTheory.PfSWUS.HMass.dens_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:56:15.461373+00:00
-- url     : https://prove2.me/submissions/fb2b99ba-79be-4505-a596-11bf08344305

import Definitions.hex_06.hex_e8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SiegelDensitiesLowAOf
import Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Definitions.hex_90.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAll
import Definitions.hex_c2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_OneVecBinaryMassOf
import Theorems.hex_a3.hex_89.Thm_PositivityTheory_PfSWUS_HMass_coreSharp
import Theorems.hex_c6.hex_1b.Thm_CompanionTheory_SWFin_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_95.hex_d0.Thm_GlobalTheory_CompanionTheory_SW_GBall_exists_unif
import Theorems.hex_9a.hex_a2.Thm_GlobalTheory_CompanionTheory_SW_GBall_q_nonprim
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.HMass
open GlobalTheory.CompanionTheory.SW.LGPrim
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers F v
local notation "𝓴" => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers F v)
local notation "res" => IsLocalRing.residue (HeightOneSpectrum.adicCompletionIntegers F v)
namespace PositivityTheory.PfSWUS.HMass
theorem _root_.solution (hSC : SharpCount) (lam : Measure (Fv F v)) (hlam : IsStdV v lam)
    (h2 : Valued.v (2 : Fv F v) = 1) (ι : Type) [Fintype ι] [DecidableEq ι] (B : Matrix ι ι (Fv F v))
    (hBs : B.IsSymm) (hBint : ∀ i j, B i j ∈ v.adicCompletionIntegers F) (hBdet : Valued.v B.det = 1)
    (M : ℕ) (hM : Fintype.card ι = 2 * M) (hM1 : 1 ≤ M) (s : Fv F v) (hsu : Valued.v s = 1) :
    ∃ D : ℝ≥0, |(D : ℝ) - 1| ≤ 2 / (Ideal.absNorm v.asIdeal : ℝ) ^ M ∧
      ∀ A : Set (Fv F v), MeasurableSet A → A ⊆ {z | Valued.v (z - s) < Valued.v s} →
        (Measure.pi fun _ : ι => lam) {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧
          (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} = (D : ℝ≥0∞) * lam A := by
  have hs : s ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hsu.le
  obtain ⟨Dp, hDp, hprim⟩ := coreSharp hSC lam hlam h2 ι B hBs hBint hBdet M hM hM1 s hs hsu
  obtain ⟨π, hπ⟩ := GlobalTheory.CompanionTheory.SW.GBall.exists_unif v
  have hqN : 1 < Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hq : (1 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hqN.le
  refine ⟨Dp, ?_, fun A hA hsub => ?_⟩
  · refine hDp.trans ?_
    have h3 : 1 / (Ideal.absNorm v.asIdeal : ℝ) ^ (2 * M - 1) ≤ 1 / (Ideal.absNorm v.asIdeal : ℝ) ^ M :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq (by omega))
    have h4 : 2 / (Ideal.absNorm v.asIdeal : ℝ) ^ M =
        1 / (Ideal.absNorm v.asIdeal : ℝ) ^ M + 1 / (Ideal.absNorm v.asIdeal : ℝ) ^ M := by ring
    rw [h4]
    linarith
  · have hball : A ⊆ {z | Valued.v (z - s) < 1} := fun z hz => by
      have := hsub hz
      rw [hsu] at this
      exact this
    rw [← hprim A hA hball]
    congr 1
    ext x
    constructor
    · rintro ⟨hx, hQ⟩
      refine ⟨hx, ?_, hQ⟩
      by_contra hnp
      have h5 := GlobalTheory.CompanionTheory.SW.GBall.q_nonprim h2 hBint hπ hx hnp
      have hlt : Valued.v ((2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) - s) < Valued.v s := hsub hQ
      have hv := Valuation.map_eq_of_sub_lt Valued.v hlt
      rw [hv, hsu] at h5
      have hlt1 : WithZero.exp (-2 : ℤ) < 1 := by
        rw [← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.2 (by norm_num)
      exact absurd h5 (not_le.2 hlt1)
    · rintro ⟨hx, -, hQ⟩
      exact ⟨hx, hQ⟩
end PositivityTheory.PfSWUS.HMass
