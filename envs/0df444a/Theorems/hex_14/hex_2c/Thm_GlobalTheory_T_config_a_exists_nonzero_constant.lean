-- Prove2me | Theorems.hex_14.hex_2c.Thm_GlobalTheory_T_config_a_exists_nonzero_constant
-- name    : GlobalTheory.T.config_a_exists_nonzero_constant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:30:51.803426+00:00
-- url     : https://prove2.me/theorems/142c84d1-34c1-5b94-be57-ff4fb5ae2c9d
-- title:
--   T: config a exists nonzero constant
-- statement:
--   The T construction uses the config a exists nonzero constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAExistsNonzeroConstantStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAExistsNonzeroConstantStatement.lean#L12-L13

import Mathlib
import Definitions.hex_6d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAExistsNonzeroConstant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAExistsNonzeroConstantStatement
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

theorem GlobalTheory.T.config_a_exists_nonzero_constant : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → ∀ e', IsEv B G.M' G₁.M' 1 H'.ι (iso0 a' H') e' → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ Φ' ∈ PolData B G.M', ∀ h, ∫ g in G.M'.dom, thetaSum F (e' (om' (g, h) Φ')) ∂G.M'.μ = κ * G₁.M'.I om₁' (e' (om' (1, h) Φ')) 1 := by sorry
