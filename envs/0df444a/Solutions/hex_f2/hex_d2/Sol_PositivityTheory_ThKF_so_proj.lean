-- Prove2me | solution 1 for PositivityTheory.ThKF.so_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:13:55.107338+00:00
-- url     : https://prove2.me/submissions/55efa8c9-6faf-4db5-8fd1-a60058bd462b

import Definitions.hex_a1.hex_8e.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsPureML
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_2c.hex_6a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Factor
import Theorems.hex_e3.hex_b1.Thm_PositivityTheory_ThKF_good_std
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_fe.hex_f1.Thm_Formalism_DivisionValues_OperatorNormFrames_exists_section
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_ExtendLineBundle_exists_section
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_92.hex_29.Thm_GlobalTheory_UnifUniq_exists_section
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_84.hex_5d.Thm_PositivityTheory_ThKF_Std_congr
import Theorems.hex_2b.hex_2a.Thm_PositivityTheory_ThKF_exists_factorOp
import Theorems.hex_f0.hex_fe.Thm_PositivityTheory_ThKF_exists_section
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKG
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace PositivityTheory.ThKF
theorem _root_.solution {ψ : AddChar (AF F) ℂ} {M : Model σ X W} (hM : M.IsGood ψ) {v₁ : Pl F} (t : E →ₐ[F] Fv F v₁) :
    ∃ π : Module.End ℂ ((Fin n × Fin d → Fv F v₁) → ℂ), (∀ x, π x ∈ Submodule.span ℂ (M.SoLoc ψ t)) ∧
      ∀ (m : ℕ) (f : Fin m → SInf F (Fin n × Fin d)) (φ : Fin m → ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ), (∀ i, Std (φ i)) →
        ∑ i, pure (f i) (φ i) ∈ M.So ψ t →
        ∑ i, pure (f i) (φ i) = ∑ i, pure (f i) (Function.update (φ i) v₁ (π (φ i v₁))) := by
  obtain ⟨π, h1, h2⟩ := exists_section (LinearMap.id : Module.End ℂ _) (Submodule.span ℂ (M.SoLoc ψ t))
  obtain ⟨O, hO⟩ := exists_factorOp (κ := Fin n × Fin d) v₁ π
  refine ⟨π, h1, fun m f φ hφ hs => ?_⟩
  have key : ∀ Φ ∈ M.So ψ t, O Φ = Φ := by
    intro Φ hΦ
    refine LinearMap.eqOn_span (g := LinearMap.id) ?_ hΦ
    rintro _ ⟨f, φ, -, h4, h5, rfl⟩
    rw [hO f φ ((good_std hM).congr h4), show π (φ v₁) = φ v₁ from h2 _ (Submodule.subset_span h5), Function.update_eq_self]
    rfl
  rw [← key _ hs, map_sum]
  exact Finset.sum_congr rfl fun i _ => hO _ _ (hφ i)
end PositivityTheory.ThKF
