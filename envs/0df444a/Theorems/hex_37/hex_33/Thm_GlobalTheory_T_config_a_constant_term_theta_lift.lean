-- Prove2me | Theorems.hex_37.hex_33.Thm_GlobalTheory_T_config_a_constant_term_theta_lift
-- name    : GlobalTheory.T.config_a_constant_term_theta_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:45:43.074877+00:00
-- url     : https://prove2.me/theorems/373375c1-f4db-519c-a15e-9344d54393d5
-- title:
--   T: config a constant term theta lift
-- statement:
--   The T construction uses the config a constant term theta lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAConstantTermThetaLiftStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAConstantTermThetaLiftStatement.lean#L12-L13

import Mathlib
import Definitions.hex_6e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAConstantTermThetaLift
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAConstantTermThetaLiftStatement
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.config_a_constant_term_theta_lift : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → ∀ X om om', IsTriple B G X om om' → ∀ Φ' ∈ PolData B G.M', ∀ c : UA σ G.V'.J → UA σ G.W.J → ℂ, (∀ g, IsCT H' (theta om' Φ' g) (c g)) → IsCT H' (G.M'.I om' Φ') (fun h => ∫ g in G.M'.dom, c g h ∂G.M'.μ) := by sorry
