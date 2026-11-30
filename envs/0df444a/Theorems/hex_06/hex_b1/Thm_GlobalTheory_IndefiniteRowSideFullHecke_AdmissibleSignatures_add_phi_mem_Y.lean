-- Prove2me | Theorems.hex_06.hex_b1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdmissibleSignatures_add_phi_mem_Y
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleSignatures.add_phi_mem_Y
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:41:44.259324+00:00
-- url     : https://prove2.me/theorems/06b1db09-dc42-4c92-9b2f-e9576e34add3
-- title:
--   Admissible Signatures: add phi mem Y
-- statement:
--   The Admissible Signatures construction uses the add phi mem Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/AdmissibleSignatures.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/AdmissibleSignatures.lean#L42-L45

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_2d.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_AdmissibleSignatures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleSignatures
open GlobalTheory.BK PowerSeries
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
  {D : BKDat O K l e a ι η H}
omit [NeZero e]

theorem GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleSignatures.add_phi_mem_Y {y' m : Vec K a ι} (hy : y' ∈ D.Y') (hm : m ∈ D.Minv) :
    y' + D.phi m ∈ D.Y := by sorry
