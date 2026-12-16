-- Prove2me | solution 1 for GlobalTheory.PeriodUniform.evalZ_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:52:54.977483+00:00
-- url     : https://prove2.me/submissions/cfcf664e-1039-4712-b2d5-49ea41cede1a

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_44.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrExtensionEtale
import Definitions.hex_82.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryEtaleStalkUnif
import Definitions.hex_ed.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryEtaleStalkFormsStatement
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightOnePrimeEtaleStalkComapStatement
import Definitions.hex_d9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericPointInOpenOfEtale
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_1a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemAssociatedOfMapEq
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMonomialLevelFormDvr
import Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsProduct
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_88.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightComapFlatHeightOneStatement
import Definitions.hex_0f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CodimOneGenerizationStalkStatement
import Definitions.hex_42.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkSpecializesCompatRingMapStatement
import Definitions.hex_06.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrMapOfCodimOnePrimeStatement
import Definitions.hex_b6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeRegularPoint
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b8.hex_17.Thm_GlobalTheory_LocM_InvFun_eval_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.PeriodUniform
namespace GlobalTheory.PeriodUniform
theorem _root_.solution {E : Type} [Field E] [NumberField E] (φ : InvFun (𝓞 E)) {X X₁ : Type} [AddCommGroup X]
    [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [AddCommGroup X₁] [Module (𝓞 E) X₁] [Module.Finite (𝓞 E) X₁]
    (e : X →ₗ[𝓞 E] X₁) (he : Function.Surjective e) (B : LinearMap.BilinForm ℤ X₁) :
    φ.evalZ (B.compl₁₂ e.toAddMonoidHom.toIntLinearMap e.toAddMonoidHom.toIntLinearMap) = φ.evalZ B :=
  φ.eval_comp he (fun a b => (B a b : ℝ))
end GlobalTheory.PeriodUniform
