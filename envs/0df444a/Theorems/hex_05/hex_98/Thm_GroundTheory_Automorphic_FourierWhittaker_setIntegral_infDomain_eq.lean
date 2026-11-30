-- Prove2me | Theorems.hex_05.hex_98.Thm_GroundTheory_Automorphic_FourierWhittaker_setIntegral_infDomain_eq
-- name    : GroundTheory.Automorphic.FourierWhittaker.setIntegral_infDomain_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:10:41.23831+00:00
-- url     : https://prove2.me/theorems/0598dd5a-0447-4c2c-ab2c-ea8e3f6aa19d
-- title:
--   Fourier Whittaker: set Integral inf Domain eq
-- statement:
--   The Fourier Whittaker construction uses the set Integral inf Domain eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L349-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AlgebraMapIntegerMemIntegralFiniteAdeles.lean#L349-L382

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

theorem GroundTheory.Automorphic.FourierWhittaker.setIntegral_infDomain_eq (g : (ι → InfiniteAdeleRing K) → ℂ) :
    ∫ y in infDomain K ι, g y ∂Measure.pi (fun _ : ι => GroundTheory.Global.infiniteAdeleMeasure K) =
      ((Measure.pi fun _ : ι => GroundTheory.Global.infiniteAdeleMeasure K) (infDomain K ι)).toReal *
        ∫ t in cube K ι, g (coordEquiv t) := by sorry
