-- Prove2me | Theorems.hex_28.hex_31.Thm_GlobalTheory_EtC_isColimit_leftFunc_and_cechConerve_levels
-- name    : GlobalTheory.EtC.isColimit_leftFunc_and_cechConerve_levels
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:24:52.740714+00:00
-- url     : https://prove2.me/theorems/2831acce-24a1-5fc0-aa52-c54d01f9ff1a
-- title:
--   Et C: is Colimit left Func and cech Conerve levels
-- statement:
--   The Et C construction uses the is Colimit left Func and cech Conerve levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsColimitLeftFuncAndCechConerveLevels.lean#L6-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsColimitLeftFuncAndCechConerveLevels.lean#L6-L28

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitLeftFuncAndCechConerveLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.isColimit_leftFunc_and_cechConerve_levels :
    ∀ (J : Type) [SmallCategory J] (D : J ⥤ Arrow CommRingCat.{0}) (c : Cocone D), IsColimit c →
      Nonempty (IsColimit (Arrow.leftFunc.mapCocone c)) ∧
      ∀ k : SimplexCategory, Nonempty (IsColimit ((CosimplicialObject.cechConerve ⋙
        (evaluation SimplexCategory CommRingCat.{0}).obj k).mapCocone c)) := by sorry
