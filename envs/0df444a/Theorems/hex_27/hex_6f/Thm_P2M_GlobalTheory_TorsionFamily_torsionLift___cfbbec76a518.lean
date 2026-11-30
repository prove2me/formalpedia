-- Prove2me | Theorems.hex_27.hex_6f.Thm_P2M_GlobalTheory_TorsionFamily_torsionLift___cfbbec76a518
-- name    : P2M_GlobalTheory_TorsionFamily_torsionLift___cfbbec76a518
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:41:28.427462+00:00
-- url     : https://prove2.me/theorems/276f851a-ef92-5763-8d38-124520be9e6e
-- title:
--   P2 M Global Theory Torsion Family torsion Lift   cfbbec76a518: P2 M Global Theory Torsion Family torsion Lift   cfbbec76a518
-- statement:
--   The P2 M Global Theory Torsion Family torsion Lift   cfbbec76a518 construction uses the P2 M Global Theory Torsion Family torsion Lift   cfbbec76a518 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniversalTorsionFamily.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniversalTorsionFamily.lean#L22-L24

import Mathlib
import Definitions.hex_94.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompPowPts
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_a6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalTorsionFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.TorsionFamily
variable {S : Scheme.{0}}

theorem P2M_GlobalTheory_TorsionFamily_torsionLift___cfbbec76a518 (G : Over S) [GrpObj G] {T : Over S} (f : T ⟶ G) (n : ℕ) (hf : f ^ n = 1) :
    torsionLift G f n hf ≫ torsion.ι G n = f := by sorry

alias «GlobalTheory».«TorsionFamily».«torsionLift_ι» := P2M_GlobalTheory_TorsionFamily_torsionLift___cfbbec76a518
