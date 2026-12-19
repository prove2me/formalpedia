-- Prove2me | Theorems.hex_26.hex_cc.Thm_GlobalTheory_ThKNZ_claimV
-- name    : GlobalTheory.ThKNZ.claimV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T23:36:50.224976+00:00
-- url     : https://prove2.me/theorems/26cc87a3-7b03-5c35-a2d9-850da8871e87
-- title:
--   Th KNZ: claim V
-- statement:
--   The Th KNZ construction uses the claim V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaNonvanishing.lean#L35-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaNonvanishing.lean#L35-L84

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_6a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermsVanishStatement
import Definitions.hex_d2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigConstantTermConeStatement
import Definitions.hex_46.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallConstantTermConeStatement
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticNonvanishingStatement
import Definitions.hex_6d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExistenceStatement
import Definitions.hex_c8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExistsStatement
import Definitions.hex_77.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTowerPropertiesStatement
import Definitions.hex_28.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroThetaRelevantStatement
import Definitions.hex_13.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroDualThetaRelevantSoStatement
import Definitions.hex_4f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewCmStatement
import Definitions.hex_2f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleEigenFactorStatement
import Definitions.hex_f5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleEigenFactorStatement
import Definitions.hex_34.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThKNZ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKNZ.claimV (hK : GlobalTheory.ThK.KP) (n : ℕ) : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    G.p + G.q = n → IsTriple B G X om om' → ∃ Φ ∈ PolData B G.M, G.M.I om Φ ≠ 0 := by sorry
