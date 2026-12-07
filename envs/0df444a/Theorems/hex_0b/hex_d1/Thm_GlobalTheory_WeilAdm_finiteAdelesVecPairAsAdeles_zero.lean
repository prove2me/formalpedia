-- Prove2me | Theorems.hex_0b.hex_d1.Thm_GlobalTheory_WeilAdm_finiteAdelesVecPairAsAdeles_zero
-- name    : GlobalTheory.WeilAdm.finiteAdelesVecPairAsAdeles_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:22:25.284113+00:00
-- url     : https://prove2.me/theorems/0bd1573f-e3b3-5756-af54-ba15c6e97070
-- title:
--   Weil Adm: finite Adeles Vec Pair As Adeles zero
-- statement:
--   The Weil Adm construction uses the finite Adeles Vec Pair As Adeles zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleLinearEquivMapsOpenFiniteSubgroupToOpen.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleLinearEquivMapsOpenFiniteSubgroupToOpen.lean#L49-L51

import Mathlib
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleLinearEquivMapsOpenFiniteSubgroupToOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilAdm

theorem GlobalTheory.WeilAdm.finiteAdelesVecPairAsAdeles_zero (F : Type) [Field F] [NumberField F] (κ : Type) :
    finE2 F (0 : (κ → FiniteAdeleRing (𝓞 F) F) × (κ → FiniteAdeleRing (𝓞 F) F)) = 0 := by sorry
