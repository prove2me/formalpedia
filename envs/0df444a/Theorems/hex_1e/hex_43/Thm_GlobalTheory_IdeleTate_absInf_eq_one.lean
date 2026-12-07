-- Prove2me | Theorems.hex_1e.hex_43.Thm_GlobalTheory_IdeleTate_absInf_eq_one
-- name    : GlobalTheory.IdeleTate.absInf_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:09:25.286798+00:00
-- url     : https://prove2.me/theorems/1e4324fe-87bc-5174-8402-ce0983aadad9
-- title:
--   Idele Tate: abs Inf eq one
-- statement:
--   The Idele Tate construction uses the abs Inf eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsInfEqOne.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsInfEqOne.lean#L39-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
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
open GlobalTheory GlobalTheory.IdeleTate
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}

theorem GlobalTheory.IdeleTate.absInf_eq_one {b : (AE F E)ˣ} (h : ∀ w, GlobalTheory.Doubling.unitInf F E w b = 1) : absInf F E b = 1 := by sorry
