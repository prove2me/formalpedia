-- Prove2me | Theorems.hex_27.hex_52.Thm_GroundTheory_Automorphic_RightCosetSpace_isFundamentalDomain_preimage_mul_right
-- name    : GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_preimage_mul_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:27:32.175176+00:00
-- url     : https://prove2.me/theorems/27529d6e-922b-535e-a151-5c671568ce01
-- title:
--   Right Coset Space: is Fundamental Domain preimage mul right
-- statement:
--   The Right Coset Space construction uses the is Fundamental Domain preimage mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L20-L32

import Mathlib
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
omit [LocallyCompactSpace H] [T2Space H]

theorem GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_preimage_mul_right (L : Subgroup H) [DiscreteTopology L]
    (ν : Measure H) (g : H) :
    IsFundamentalDomain L ((· * g) ⁻¹' fundamentalDomain L) ν := by sorry
