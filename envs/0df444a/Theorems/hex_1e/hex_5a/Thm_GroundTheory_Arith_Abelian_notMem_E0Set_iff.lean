-- Prove2me | Theorems.hex_1e.hex_5a.Thm_GroundTheory_Arith_Abelian_notMem_E0Set_iff
-- name    : GroundTheory.Arith.Abelian.notMem_E0Set_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:24:23.369737+00:00
-- url     : https://prove2.me/theorems/1e5a6c4e-8013-527b-ba58-b76fcecc5b4d
-- title:
--   Abelian: not Mem E0 Set iff
-- statement:
--   The Abelian construction uses the not Mem E0 Set iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L103-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L103-L106

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
omit [IsFractionRing 𝒪 K]

theorem GroundTheory.Arith.Abelian.notMem_E0Set_iff (P : (curveK K W).Point) :
    P ∉ E0Set K W ↔ ∃ (x y : 𝒪) (h : (curveK K W).Nonsingular (ι x) (ι y)),
      P = .some _ _ h ∧ ¬(curveRed W).Nonsingular (residue 𝒪 x) (residue 𝒪 y) := by sorry
