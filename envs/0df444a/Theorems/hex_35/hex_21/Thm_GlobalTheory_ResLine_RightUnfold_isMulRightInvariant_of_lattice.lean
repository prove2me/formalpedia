-- Prove2me | Theorems.hex_35.hex_21.Thm_GlobalTheory_ResLine_RightUnfold_isMulRightInvariant_of_lattice
-- name    : GlobalTheory.ResLine.RightUnfold.isMulRightInvariant_of_lattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T04:04:07.565466+00:00
-- url     : https://prove2.me/theorems/3521cfbb-9cc2-5f2c-92d0-9fc68ef84ef3
-- title:
--   Right Unfold: is Mul Right Invariant of lattice
-- statement:
--   The Right Unfold construction uses the is Mul Right Invariant of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularAndLintegralUnfoldOfLattice.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularAndLintegralUnfoldOfLattice.lean#L8-L33

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_fd.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularAndLintegralUnfoldOfLattice
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
open GlobalTheory GlobalTheory.ResLine GlobalTheory.ResLine.RightUnfold

theorem GlobalTheory.ResLine.RightUnfold.isMulRightInvariant_of_lattice {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] (Λ : Subgroup G)
    [Countable Λ] (𝓑 : Set G) (h𝓑 : IsFundamentalDomain Λ 𝓑 ν) (hfin : ν 𝓑 ≠ ⊤) :
    ν.IsMulRightInvariant := by sorry
