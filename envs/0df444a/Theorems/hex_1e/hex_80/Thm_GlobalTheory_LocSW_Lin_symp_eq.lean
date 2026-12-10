-- Prove2me | Theorems.hex_1e.hex_80.Thm_GlobalTheory_LocSW_Lin_symp_eq
-- name    : GlobalTheory.LocSW.Lin.symp_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T21:05:25.887829+00:00
-- url     : https://prove2.me/theorems/1e80cc95-4738-5bd4-87b7-9d1c1417edee
-- title:
--   Lin: symp eq
-- statement:
--   The Lin construction uses the symp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L78-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L78-L89

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Definitions.hex_96.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantLinOm
import Theorems.hex_28.hex_2a.Thm_GlobalTheory_HypPair_symp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.LocSW GlobalTheory.LocSW.Lin
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] {c : A →ₐ[k] A} {δ : A} {β ν κ : Type} [Fintype β]
  [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ] {JB : Matrix β β A} [Invertible (2 : k)]
omit [DecidableEq β]

theorem GlobalTheory.LocSW.Lin.symp_eq (hq : IsQuad c δ) (hJ : ∀ i j, c (JB j i) = -JB i j) (x y : Matrix (Fin 2) β A) :
    WeilM.symp c (-1) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) A) JB x y = trB c JB (x 0) (y 1) - trB c JB (y 0) (x 1) := by sorry
