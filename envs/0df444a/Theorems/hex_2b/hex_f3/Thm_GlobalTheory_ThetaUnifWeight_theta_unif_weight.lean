-- Prove2me | Theorems.hex_2b.hex_f3.Thm_GlobalTheory_ThetaUnifWeight_theta_unif_weight
-- name    : GlobalTheory.ThetaUnifWeight.theta_unif_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:30:09.193109+00:00
-- url     : https://prove2.me/theorems/2bf3e595-e5cb-53d0-89e7-afbf5708d4ce
-- title:
--   Theta Unif Weight: theta unif weight
-- statement:
--   The Theta Unif Weight construction uses the theta unif weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyBoundedUniformly.lean#L99-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyBoundedUniformly.lean#L99-L154

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_83.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecay
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnif
import Definitions.hex_88.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyBoundedUniformly
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaUnifWeight
open GlobalTheory.HeisSchA GlobalTheory.XTermDecay GlobalTheory.DiffDecay GlobalTheory.ThKSoDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThetaUnifWeight.theta_unif_weight : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (T : Type) (Ψ : T → Fn F n d), (∀ t, Ψ t ∈ M.So B.ψ B.τ₁) →
    (∀ l ∈ (adeleClass F).adm (Fin n × Fin d), ∃ C : ℝ, ∀ t, ‖l (Ψ t)‖ ≤ C) →
    ∃ k : ℕ, ∀ w : T → ℝ, (∀ t, 0 ≤ w t) → (∀ l ∈ (adeleClass F).adm (Fin n × Fin d), ∃ C : ℝ, ∀ t, w t * ‖l (Ψ t)‖ ≤ C) →
      ∃ C : ℝ, ∀ t g h, w t * ‖theta om (Ψ t) g h‖ ≤ C * (ht h : ℝ) ^ k := by sorry
