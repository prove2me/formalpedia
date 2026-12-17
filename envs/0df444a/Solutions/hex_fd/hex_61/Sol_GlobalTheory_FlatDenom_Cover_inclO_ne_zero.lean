-- Prove2me | solution 1 for GlobalTheory.FlatDenom.Cover.inclO_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:00:08.79174+00:00
-- url     : https://prove2.me/submissions/d19f7fe8-257c-485a-aec0-6ec1c946b267

import Mathlib
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrPtOfClosedPoint
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartStatementHolds
import Definitions.hex_5b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointFactorsOpenImmersion
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelChangeMap
import Definitions.hex_b1.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulipointLiftToFinerLevelCompleteDVR
import Definitions.hex_52.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodLevelMultipleSameAdelicPart
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStable
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_f6.hex_ae.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExtPtUnique
import Definitions.hex_07.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenImmersionCompStructureEqGeneric
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatCore GlobalTheory.LineNorm GlobalTheory.FlatModel
open GlobalTheory.FlatDenom
noncomputable section
open GlobalTheory GlobalTheory.FlatDenom GlobalTheory.FlatDenom.Cover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l l' : Level H} {Xo : Moduli Dw l} {Xo' : Moduli Dw l'} {c : Coeff l} {c' : Coeff l'}
  (Y : Model Xo' c' (algebraMap (𝓞 c'.F) c'.F)) (r : Xo'.XF c' ⟶ Xo.XF c)
  (ν : SABMap Y.oF.t Xo.univ.t (r ≫ pullback.fst _ _))
namespace GlobalTheory.FlatDenom.Cover
theorem _root_.solution (hle : c.F ≤ c'.F) {a : 𝓞 c.F} (ha : a ≠ 0) : inclO hle a ≠ 0 := fun h => ha (by
  have h1 : IntermediateField.inclusion hle (algebraMap (𝓞 c.F) c.F a) = 0 := congrArg (algebraMap (𝓞 c'.F) c'.F) h
  exact RingOfIntegers.coe_eq_zero_iff.1 ((map_eq_zero _).1 h1))
end GlobalTheory.FlatDenom.Cover
