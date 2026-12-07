-- Prove2me | Theorems.hex_02.hex_ce.Thm_P2M_GlobalTheory_IterBochner_continuous_cA__e9f6a022af96
-- name    : P2M_GlobalTheory_IterBochner_continuous_cA__e9f6a022af96
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:30.648752+00:00
-- url     : https://prove2.me/theorems/02ce8c07-7294-58fd-973e-32a27cfbe0d9
-- title:
--   P2 M Global Theory Iter Bochner continuous c A  e9f6a022af96: P2 M Global Theory Iter Bochner continuous c A  e9f6a022af96
-- statement:
--   The P2 M Global Theory Iter Bochner continuous c A  e9f6a022af96 construction uses the P2 M Global Theory Iter Bochner continuous c A  e9f6a022af96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L228-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L228-L231

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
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
open GlobalTheory GlobalTheory.IterBochner
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_IterBochner_continuous_cA__e9f6a022af96 : Continuous (cA (F := F) (E := E) σ) := by sorry

alias «GlobalTheory».«IterBochner».«continuous_cA'» := P2M_GlobalTheory_IterBochner_continuous_cA__e9f6a022af96
