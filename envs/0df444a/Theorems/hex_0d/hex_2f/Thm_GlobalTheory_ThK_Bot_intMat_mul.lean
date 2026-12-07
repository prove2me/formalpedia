-- Prove2me | Theorems.hex_0d.hex_2f.Thm_GlobalTheory_ThK_Bot_intMat_mul
-- name    : GlobalTheory.ThK.Bot.intMat_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:48:00.341493+00:00
-- url     : https://prove2.me/theorems/0d2fe549-eb80-5529-9848-6b9b8f9288d6
-- title:
--   Bot: int Mat mul
-- statement:
--   The Bot construction uses the int Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalFunctionLatticeSupport.lean#L18-L22

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_07.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupport
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n d : ℕ}

theorem GlobalTheory.ThK.Bot.intMat_mul {A : Matrix (Fin n) (Fin n) (Fv F v)} {M : Matrix (Fin n) (Fin d) (Fv F v)}
    (hA : ∀ i j, A i j ∈ v.adicCompletionIntegers F) (hM : ∀ i j, M i j ∈ v.adicCompletionIntegers F) :
    ∀ i j, (A * M) i j ∈ v.adicCompletionIntegers F := by sorry
