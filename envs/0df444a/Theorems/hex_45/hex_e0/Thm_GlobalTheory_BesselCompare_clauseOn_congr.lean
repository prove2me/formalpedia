-- Prove2me | Theorems.hex_45.hex_e0.Thm_GlobalTheory_BesselCompare_clauseOn_congr
-- name    : GlobalTheory.BesselCompare.clauseOn_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:29:18.210192+00:00
-- url     : https://prove2.me/theorems/45e004e9-6744-558f-863d-bcea89382868
-- title:
--   Bessel Compare: clause On congr
-- statement:
--   The Bessel Compare construction uses the clause On congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L353-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L353-L357

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
open GlobalTheory GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.BesselCompare.clauseOn_congr {H H' : Subgroup (GA D B)} {χ χ' : GA D B → ℂ} (h : H = H') (hχ : ∀ n ∈ H', χ n = χ' n)
    (μ : Measure (GA D A)) (𝓕 s φ F C a) : ClauseOn H χ μ 𝓕 s φ F C a ↔ ClauseOn H' χ' μ 𝓕 s φ F C a := by sorry
