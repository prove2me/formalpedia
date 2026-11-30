-- Prove2me | Theorems.hex_2c.hex_2e.Thm_GroundTheory_Automorphic_FourierWhittaker_mem_fundamentalSetInfinite_iff
-- name    : GroundTheory.Automorphic.FourierWhittaker.mem_fundamentalSetInfinite_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:07:15.052568+00:00
-- url     : https://prove2.me/theorems/2c2e4188-734a-589b-a34b-6f4d464c6691
-- title:
--   Fourier Whittaker: mem fundamental Set Infinite iff
-- statement:
--   The Fourier Whittaker construction uses the mem fundamental Set Infinite iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L63-L65

import Mathlib
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Definitions.hex_03.hex_9b.Def_GroundTheory_GlobalFields_TateThesis_LatticePoisson
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.mem_fundamentalSetInfinite_iff (y : InfiniteAdeleRing K) :
    y ∈ GroundTheory.Global.fundamentalSetInfinite K ↔ ∀ j, coordOf y j ∈ Ico (0 : ℝ) 1 := by sorry
