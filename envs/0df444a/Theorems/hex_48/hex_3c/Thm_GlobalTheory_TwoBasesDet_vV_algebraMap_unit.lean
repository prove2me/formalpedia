-- Prove2me | Theorems.hex_48.hex_3c.Thm_GlobalTheory_TwoBasesDet_vV_algebraMap_unit
-- name    : GlobalTheory.TwoBasesDet.vV_algebraMap_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:30.752201+00:00
-- url     : https://prove2.me/theorems/483cbcee-d72d-536e-bd51-9cc5597278b4
-- title:
--   Two Bases Det: v V algebra Map unit
-- statement:
--   The Two Bases Det construction uses the v V algebra Map unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetValuationsSumZeroSameLocalLattice.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetValuationsSumZeroSameLocalLattice.lean#L27-L33

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetValuationsSumZeroSameLocalLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj
open GlobalTheory GlobalTheory.TwoBasesDet

theorem GlobalTheory.TwoBasesDet.vV_algebraMap_unit (V : Type) {K' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K'] [Algebra V K'] [IsFractionRing V K'] {u : V} (hu : IsUnit u) :
    vV V (algebraMap V K' u) = 0 := by sorry
