-- Prove2me | Theorems.hex_42.hex_d0.Thm_Formalism_L2_SG_PoincareInHH_Cut_mul_sub_one_mulVec
-- name    : Formalism.L2.SG.PoincareInHH.Cut.mul_sub_one_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:00:32.200167+00:00
-- url     : https://prove2.me/theorems/42d08ce6-ef8d-5edc-b12a-6cf1236bc81a
-- title:
--   Cut: mul sub one mul Vec
-- statement:
--   The Cut construction uses the mul sub one mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L299-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L299-L303

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {X u}

theorem Formalism.L2.SG.PoincareInHH.Cut.mul_sub_one_mulVec (a b : X.B.I.Gf) (y : VA X.B.I) :
    (X.B.I.fmat (a * b) - 1) *ᵥ y = X.B.I.fmat a *ᵥ ((X.B.I.fmat b - 1) *ᵥ y) + (X.B.I.fmat a - 1) *ᵥ y := by sorry
