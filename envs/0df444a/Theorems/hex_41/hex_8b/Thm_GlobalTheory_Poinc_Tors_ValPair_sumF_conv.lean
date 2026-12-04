-- Prove2me | Theorems.hex_41.hex_8b.Thm_GlobalTheory_Poinc_Tors_ValPair_sumF_conv
-- name    : GlobalTheory.Poinc.Tors.ValPair.sumF_conv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:33:35.469916+00:00
-- url     : https://prove2.me/theorems/418bf6a0-12d6-5d7a-83be-1239cd1e97f1
-- title:
--   Val Pair: sum F conv
-- statement:
--   The Val Pair construction uses the sum F conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionValueEqAdicSumAtImageOfZeroPair.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionValueEqAdicSumAtImageOfZeroPair.lean#L68-L75

import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderAny
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_0c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumIOfFinite
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaTableAlgClosedCompleteSingleValued
import Definitions.hex_d5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueEqAdicSumAtImageOfZeroPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Tors GlobalTheory.Poinc.Tors.ValPair
open GlobalTheory.AdicSum
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {F : Type} [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.Poinc.Tors.ValPair.sumF_conv (hI : AdmBase R I) {X : Type} [AddCommGroup X] {a b c : X → F} {r r' r'' : F}
    (ha : SumF I F a r) (hb : SumF I F b r') (hc : ∀ α, SumF I F (fun χ => a χ * b (α - χ)) (c α))
    (h : SumF I F c r'') : r'' = r * r' := by sorry
