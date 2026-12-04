-- Prove2me | Theorems.hex_25.hex_1a.Thm_PositivityTheory_ThKF_exists_beta
-- name    : PositivityTheory.ThKF.exists_beta
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:48:20.496995+00:00
-- url     : https://prove2.me/theorems/251a52bd-f0c3-5946-8c1b-0efdc104e8af
-- title:
--   Th KF: exists beta
-- statement:
--   The Th KF construction uses the exists beta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsBeta.lean#L54-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/ExistsBeta.lean#L54-L71

import Definitions.hex_f0.hex_40.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero
import Definitions.hex_95.hex_79.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_AdmDef
import Definitions.hex_d7.hex_13.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_IntegrableOnRight
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_05.hex_e0.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsBeta
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped ComplexConjugate

theorem PositivityTheory.ThKF.exists_beta {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] (𝓕 : Set G) (μ : Measure G)
    {Q : Type} [AddCommGroup Q] [Module ℂ Q] (u : Q →ₗ[ℂ] (G → ℂ)) (hc : ∀ x, Continuous (u x))
    (h2 : ∀ x, IntegrableOn (fun g => ‖u x g‖ ^ 2) 𝓕 μ) :
    ∃ β : Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ, (∀ x y, β x y = ∫ g in 𝓕, conj (u x g) * u y g ∂μ) ∧
      (∀ x y, β x y = starRingEnd ℂ (β y x)) ∧ ∀ x, 0 ≤ (β x x).re := by sorry
