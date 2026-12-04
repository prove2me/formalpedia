-- Prove2me | Theorems.hex_42.hex_bc.Thm_GlobalTheory_HodgeCoh_algTrace_of_isPushout
-- name    : GlobalTheory.HodgeCoh.algTrace_of_isPushout
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:44:55.081158+00:00
-- url     : https://prove2.me/theorems/42bcd7fa-4ff9-552b-9da4-df277a268b78
-- title:
--   Hodge Coh: alg Trace of is Pushout
-- statement:
--   The Hodge Coh construction uses the alg Trace of is Pushout property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SurjectiveOfLocallySurjective.lean#L88-L92

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable (B B' : Type*) [CommRing B] [CommRing B'] [Algebra B B'] [Module.Finite B B']
  [Module.Projective B B']
variable {B B'}

theorem GlobalTheory.HodgeCoh.algTrace_of_isPushout {C C' : Type*} [CommRing C] [CommRing C'] [Algebra B C]
    [Algebra C C'] [Algebra B' C'] [Algebra B C'] [IsScalarTower B C C'] [IsScalarTower B B' C']
    [Module.Finite C C'] [Module.Projective C C'] [h : Algebra.IsPushout B C B' C'] (b : B') :
    algTrace C C' (algebraMap B' C' b) = algebraMap B C (algTrace B B' b) := by sorry
