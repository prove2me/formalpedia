-- Prove2me | Theorems.hex_1d.hex_c4.Thm_GroundTheory_Automorphic_Measures_LinearChart_modularCharacter_eq_one_of_mem
-- name    : GroundTheory.Automorphic.Measures.LinearChart.modularCharacter_eq_one_of_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:08:29.155738+00:00
-- url     : https://prove2.me/theorems/1dc4df7b-99ba-5402-ad7d-9a60b80e46be
-- title:
--   Linear Chart: modular Character eq one of mem
-- statement:
--   The Linear Chart construction uses the modular Character eq one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedInv.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedInv.lean#L48-L51

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Theorems.hex_68.hex_eb.Thm_GroundTheory_Automorphic_Parabolic_modularCharacter_eq_one_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Measures
open GroundTheory.Automorphic.Measures.LinearChart
open MeasureTheory Measure Set
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Fintype ι]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (C : LinearChart F ι G) (μ₀ : Measure (ι → F)) [μ₀.IsAddHaarMeasure]
include C

theorem GroundTheory.Automorphic.Measures.LinearChart.modularCharacter_eq_one_of_mem {V : OpenSubgroup G} (hV : IsCompact (V : Set G)) {v : G}
    (hv : v ∈ V) : modularCharacter v = 1 := by sorry
