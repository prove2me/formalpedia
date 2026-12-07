-- Prove2me | Theorems.hex_47.hex_02.Thm_GlobalTheory_EvAdm_indicator_coset_scaledInt_mem_SB
-- name    : GlobalTheory.EvAdm.indicator_coset_scaledInt_mem_SB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:08:32.78094+00:00
-- url     : https://prove2.me/theorems/4702ab9d-e252-5ea1-b759-2a50166b0b66
-- title:
--   Ev Adm: indicator coset scaled Int mem SB
-- statement:
--   The Ev Adm construction uses the indicator coset scaled Int mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledCosetIndicatorSchwartz.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledCosetIndicatorSchwartz.lean#L42-L60

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_69.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledCosetIndicatorSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
open GlobalTheory GlobalTheory.EvAdm

theorem GlobalTheory.EvAdm.indicator_coset_scaledInt_mem_SB : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (a : F), a ≠ 0 →
    ∀ r : κ → FiniteAdeleRing (𝓞 F) F,
      {y | y - r ∈ GlobalTheory.EvAdm.scaledInt F κ a}.indicator (fun _ => (1 : ℂ)) ∈ SB (κ → FiniteAdeleRing (𝓞 F) F) := by sorry
