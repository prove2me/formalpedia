-- Prove2me | solution 1 for GlobalTheory.intFrames_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:49:38.747677+00:00
-- url     : https://prove2.me/submissions/7febf9ec-8a44-4d34-ba4e-798b4c6d98e8

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_b6.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnitIndepOfCharts
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_f7.hex_6c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadAlg
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_6d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointFieldFromTestRingStatement
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_da.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieFreePf
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_81.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIntegralFramesModelInvertiblePushforward
import Theorems.hex_7e.hex_e8.Thm_Formalism_L2_Pj_intFrames
import Theorems.hex_52.hex_2b.Thm_Formalism_L2_Pj_lieFree
import Theorems.hex_39.hex_5e.Thm_Formalism_L2_Pj_thetaFrame_of
import Theorems.hex_58.hex_4b.Thm_GlobalTheory_Frames_framedPoint_field_fromTest
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution : _root_.ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeSt → _root_.ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H)
      (l : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l) (c : _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l), _root_.Formalism.L2.Pj.IntFramesSt Xo c :=
  fun hBase hTwist E _ _ _ H Dw l Xo c =>
    _root_.Formalism.L2.Pj.intFrames Xo c _root_.ReciprocityTheory.ChartRestriction.G.Out.CubePf.cubePull (_root_.Formalism.L2.Pj.lieFree Xo c) (_root_.Formalism.L2.Pj.thetaFrame_of Xo c hTwist)
      (_root_.GlobalTheory.Frames.framedPoint_field_fromTest hBase E H Dw l Xo c)
end _root_.GlobalTheory
end GlobalTheory
