-- Prove2me | Theorems.hex_21.hex_65.Thm_GlobalTheory_SympChangeBij_hasOpB_of_mem_closure
-- name    : GlobalTheory.SympChangeBij.hasOpB_of_mem_closure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:44:02.003672+00:00
-- url     : https://prove2.me/theorems/21659332-699b-5420-bac1-b20874d5fa99
-- title:
--   Symp Change Bij: has Op B of mem closure
-- statement:
--   The Symp Change Bij construction uses the has Op B of mem closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasOpBOfMemClosure.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasOpBOfMemClosure.lean#L79-L81

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_12.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOpBOfMemClosure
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
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.SympChangeBij
open GlobalTheory.SympChange
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
variable [NumberField F]

theorem GlobalTheory.SympChangeBij.hasOpB_of_mem_closure {ψ : AddChar (AF F) ℂ} (hgen : ∀ G ∈ gens (F := F) (κ := κ), HasOpB ψ G) :
    ∀ G ∈ Submonoid.closure (gens (F := F) (κ := κ)), HasOpB ψ G := by sorry
