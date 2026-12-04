-- Prove2me | Theorems.hex_24.hex_ac.Thm_GlobalTheory_RallisBottom_isWeil_posSig
-- name    : GlobalTheory.RallisBottom.isWeil_posSig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:46:16.786482+00:00
-- url     : https://prove2.me/theorems/24ac9568-8bbe-56cd-bf51-3773591ff742
-- title:
--   Rallis Bottom: is Weil pos Sig
-- statement:
--   The Rallis Bottom construction uses the is Weil pos Sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFunOPosSigIff.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFunOPosSigIff.lean#L32-L46

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_c6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassSignature
import Definitions.hex_0b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunOPosSigIff
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid (neg)
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.RallisBottom
variable {D : D7}

theorem GlobalTheory.RallisBottom.isWeil_posSig {ψ : AddChar (AF D.host.F) ℂ} {A WW : HSp D} {χA χW : (AE D)ˣ →* Circle} {ω : GlobalTheory.Grid.WRep A WW}
    (h : GlobalTheory.Grid.IsWeil ψ true A WW χA χW ω) : GlobalTheory.Grid.IsWeil ψ true (posSig A) WW χA χW ω := by sorry
