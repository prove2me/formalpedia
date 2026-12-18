-- Prove2me | Theorems.hex_43.hex_a3.Thm_GlobalTheory_ThKFubQOne_ctFubini
-- name    : GlobalTheory.ThKFubQOne.ctFubini
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:13:12.908926+00:00
-- url     : https://prove2.me/theorems/43a37656-c020-575e-a126-d8b4efe253be
-- title:
--   Th KFub QOne: ct Fubini
-- statement:
--   The Th KFub QOne construction uses the ct Fubini property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBConstantTermThetaLift.lean#L62-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBConstantTermThetaLift.lean#L62-L115

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoundedHeightReductionStatement
import Definitions.hex_35.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBConstantTermThetaLift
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
noncomputable section
open GlobalTheory GlobalTheory.ThKFubQOne
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.ThKFubQOne.ctFubini : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' → ∀ X om om', IsTriple B G X om om' → ∀ Φ ∈ PolData B G.M, ∀ c : UA σ G.V.J → UA σ G.W.J → ℂ, (∀ g, IsCT H' (theta om Φ g) (c g)) → IsCT H' (G.M.I om Φ) (fun h => ∫ g in G.M.dom, c g h ∂G.M.μ) := by sorry
