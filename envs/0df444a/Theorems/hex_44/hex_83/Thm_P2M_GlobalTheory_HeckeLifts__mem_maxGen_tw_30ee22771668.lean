-- Prove2me | Theorems.hex_44.hex_83.Thm_P2M_GlobalTheory_HeckeLifts__mem_maxGen_tw_30ee22771668
-- name    : P2M_GlobalTheory_HeckeLifts__mem_maxGen_tw_30ee22771668
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:25.818092+00:00
-- url     : https://prove2.me/theorems/448355b6-eb10-5123-9d70-e474ca23e2ee
-- title:
--   P2 M Global Theory Hecke Lifts  mem max Gen tw 30ee22771668: P2 M Global Theory Hecke Lifts  mem max Gen tw 30ee22771668
-- statement:
--   The P2 M Global Theory Hecke Lifts  mem max Gen tw 30ee22771668 construction uses the P2 M Global Theory Hecke Lifts  mem max Gen tw 30ee22771668 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeThetaLiftTwistedModelIffUntwisted.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeThetaLiftTwistedModelIffUntwisted.lean#L44-L50

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
import Definitions.hex_1e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeThetaLiftTwistedModelIffUntwisted
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open Formalism.L2.Col
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.HeckeLifts₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {s : Bool} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem P2M_GlobalTheory_HeckeLifts__mem_maxGen_tw_30ee22771668 (a : Module.End ℂ E) (μ : ℂ) (v : Tw s E) :
    v ∈ Module.End.maxGenEigenspace (Tw.map s a : Module.End ℂ (Tw s E)) μ ↔ Tw.out v ∈ a.maxGenEigenspace (cj s μ) := by sorry

alias «GlobalTheory».«HeckeLifts₂».«mem_maxGen_tw» := P2M_GlobalTheory_HeckeLifts__mem_maxGen_tw_30ee22771668
