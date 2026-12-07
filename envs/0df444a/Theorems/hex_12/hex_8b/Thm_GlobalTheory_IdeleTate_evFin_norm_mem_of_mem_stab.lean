-- Prove2me | Theorems.hex_12.hex_8b.Thm_GlobalTheory_IdeleTate_evFin_norm_mem_of_mem_stab
-- name    : GlobalTheory.IdeleTate.evFin_norm_mem_of_mem_stab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:01:44.001048+00:00
-- url     : https://prove2.me/theorems/128b49ff-a414-585f-a001-ff42002e30fa
-- title:
--   Idele Tate: ev Fin norm mem of mem stab
-- statement:
--   The Idele Tate construction uses the ev Fin norm mem of mem stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleStabilizerAbsFiniteEqOne.lean#L18-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleStabilizerAbsFiniteEqOne.lean#L18-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerAbsFiniteEqOne
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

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
open GlobalTheory GlobalTheory.IdeleTate
open GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.IdeleTate.evFin_norm_mem_of_mem_stab {u : (AE F E)ˣ} (hu : u ∈ stab F E) (v : HeightOneSpectrum (𝓞 F)) :
    evFin F v (Algebra.norm (AF F) (u : AE F E)) ∈ v.adicCompletionIntegers F := by sorry
