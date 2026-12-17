-- Prove2me | Theorems.hex_45.hex_ed.Thm_GlobalTheory_FlatDenom_Cover_exists_local
-- name    : GlobalTheory.FlatDenom.Cover.exists_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:12:46.394482+00:00
-- url     : https://prove2.me/theorems/45ed2aa8-4817-50c4-a323-9dfdce3e73f3
-- title:
--   Cover: exists local
-- statement:
--   The Cover construction uses the exists local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpenImmersionCompStructureEqGeneric.lean#L535-L569
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpenImmersionCompStructureEqGeneric.lean#L535-L569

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
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_91.Thm_GlobalTheory_MapToProj_exists_local
import Theorems.hex_6a.hex_02.Thm_GlobalTheory_ModelSum_UnionAmple_Part_exists_local
import Theorems.hex_f2.hex_f8.Thm_GlobalTheory_SS_PlacesExt_exists_local
import Theorems.hex_27.hex_38.Thm_GlobalTheory_SchemeHomsFromPoints_exists_local
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_4e.hex_30.Thm_GlobalTheory_ZH_PowSec_exists_local
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_ZM_OpenFamily_Covered_exists_local
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
omit ν

theorem GlobalTheory.FlatDenom.Cover.exists_local {hle : c.F ≤ c'.F} (hr : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫
      spMap (IntermediateField.inclusion hle).toRingHom) (Z : Comp Xo c) {R : Type} [CommRing R]
    {ξ : Sp R ⟶ Y.X} {b : 𝓞 c'.F →+* R} (hb : ξ ≫ Y.s = spMap b) {k : Type} [Field k] [Algebra c.F k] (ψ : R →+* k)
    {zz : Sp k ⟶ Xo'.XF c'} {z : FrPt Xo c k} (hz : zz ≫ Y.j = spMap ψ ≫ ξ) (hzr : zz ≫ r = GlobalTheory.AllWt.ptF z)
    (hZ : LiesOn Z z) :
    ∃ (𝔮 : Ideal R) (_ : 𝔮.IsPrime) (_ : Algebra c.F (Localization.AtPrime 𝔮))
      (yy : Sp (Localization.AtPrime 𝔮) ⟶ Xo'.XF c') (y : FrPt Xo c (Localization.AtPrime 𝔮))
      (ι : Localization.AtPrime 𝔮 →ₐ[c.F] k), (∀ a, ψ a = ι (algebraMap R _ a)) ∧
      yy ≫ Y.j = spMap (algebraMap R (Localization.AtPrime 𝔮)) ≫ ξ ∧ yy ≫ r = GlobalTheory.AllWt.ptF y ∧ LiesOn Z y := by sorry
