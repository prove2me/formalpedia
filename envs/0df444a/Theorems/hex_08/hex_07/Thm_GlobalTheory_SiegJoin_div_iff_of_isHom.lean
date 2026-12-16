-- Prove2me | Theorems.hex_08.hex_07.Thm_GlobalTheory_SiegJoin_div_iff_of_isHom
-- name    : GlobalTheory.SiegJoin.div_iff_of_isHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:41:29.439617+00:00
-- url     : https://prove2.me/theorems/080783f9-16f9-5256-a962-15f6e416b020
-- title:
--   Sieg Join: div iff of is Hom
-- statement:
--   The Sieg Join construction uses the div iff of is Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalProjectiveToricMinorModel.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalProjectiveToricMinorModel.lean#L32-L38

import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_5b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalModelThetaTupleMaximalMinorsStatement
import Definitions.hex_12.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ZarhinGeometricOfSemistableReductionStatement
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemHasTestsOfRealPointStatement
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableReductionPpavPadicFieldStatement
import Definitions.hex_f2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationExistenceAndTorsionStatementsStatement
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedStalkOfRingOn
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_e4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveToricMinorModel
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SiegJoin
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.SiegJoin.div_iff_of_isHom {X M : RatModel o Ω} {f : M.Z ⟶ X.Z} (hf : X.IsHom M (AlgHom.id o Ω) f) {J : Type}
    {t : J → Ω} (hX : X.HasDiv t) (z : M.Z) (x : J) : M.Div t x z ↔ X.Div t x (f z) := by sorry
