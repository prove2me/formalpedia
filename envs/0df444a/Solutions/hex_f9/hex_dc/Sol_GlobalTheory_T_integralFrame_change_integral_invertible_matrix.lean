-- Prove2me | solution 1 for GlobalTheory.T.integralFrame_change_integral_invertible_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:20:07.754906+00:00
-- url     : https://prove2.me/submissions/6d8fe415-dab9-4f85-a077-991921896b5d

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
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
import Definitions.hex_7a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrixStatement
import Theorems.hex_cf.hex_17.Thm_GlobalTheory_IntRebase_intRebase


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Out.SecBaseChangeSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), Formalism.L2.PjFree.IntRebase Xo c := by
  first | exact @GlobalTheory.IntRebase.intRebase | exact GlobalTheory.IntRebase.intRebase | (intros; apply GlobalTheory.IntRebase.intRebase <;> assumption)
end _root_.GlobalTheory.T
