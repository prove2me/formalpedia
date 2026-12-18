-- Prove2me | Theorems.hex_3b.hex_d8.Thm_GlobalTheory_ThK_Bot_Asm_eq_prod_mul
-- name    : GlobalTheory.ThK.Bot.Asm.eq_prod_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T05:29:37.942335+00:00
-- url     : https://prove2.me/theorems/3bd83ea4-9fcc-5508-a6ac-d9f186fdfec6
-- title:
--   Asm: eq prod mul
-- statement:
--   The Asm construction uses the eq prod mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingLFunctionSpecialValue.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingLFunctionSpecialValue.lean#L30-L32

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_bb.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoublingOfHermitianSpaceStatement
import Definitions.hex_33.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingSeesawIdentityStatement
import Definitions.hex_4b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralUnfoldingStatement
import Definitions.hex_64.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralOrbitDecompositionStatement
import Definitions.hex_f2.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralLocalFactorizationStatement
import Definitions.hex_15.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralNonvanishingStatement
import Definitions.hex_4a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedExponentStatement
import Definitions.hex_9e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAnalyticNonvanishingDenominatorStatement
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTorsionPointCompat
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitive
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLFunctionSpecialValue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.Asm

theorem GlobalTheory.ThK.Bot.Asm.eq_prod_mul {ι : Type} (T : Finset ι) (z : ι → ℂ) (P Q : ℂ) (hP : HasProd z P)
    (hQ : HasProd (fun v : {v : ι // v ∉ T} => z v.1) Q) : P = (∏ v ∈ T, z v) * Q := by sorry
