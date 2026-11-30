-- Prove2me | Theorems.hex_32.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Inter_SemilocMaxIdeals_one_notMem_f81969489234
-- name    : P2M_GroundTheory_Heights__Heights_Inter_SemilocMaxIdeals_one_notMem_f81969489234
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T04:24:15.356863+00:00
-- url     : https://prove2.me/theorems/327b894d-1235-417b-bd89-a43f9e6c30be
-- title:
--   P2 M Ground Theory Heights  Heights Inter Semiloc Max Ideals one not Mem f81969489234: P2 M Ground Theory Heights  Heights Inter Semiloc Max Ideals one not Mem f81969489234
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Semiloc Max Ideals one not Mem f81969489234 construction uses the P2 M Ground Theory Heights  Heights Inter Semiloc Max Ideals one not Mem f81969489234 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PSemilocMaxIdeals.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PSemilocMaxIdeals.lean#L28-L29

import Mathlib
import Definitions.hex_74.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocMaxIdeals
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StFibreOverFinite
import Definitions.hex_d6.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocIntegral
import Definitions.hex_04.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsLocRingDimOne
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_7d.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocMaxIdeals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.Inter.SemilocMaxIdeals
open regularityLocalFlat_holds
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  (P : Ideal (MRing ι)) [P.IsPrime] (𝒲 : Set (Ideal (MRing ι)))

theorem P2M_GroundTheory_Heights__Heights_Inter_SemilocMaxIdeals_one_notMem_f81969489234 {I : Ideal (MRing ι)} (hI : I.IsPrime) : (1 : MRing ι) ∉ I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«SemilocMaxIdeals».«one_notMem» := P2M_GroundTheory_Heights__Heights_Inter_SemilocMaxIdeals_one_notMem_f81969489234
