-- Prove2me | solution 1 for GlobalTheory.FunObj.IsSBArgs.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:51:23.4933+00:00
-- url     : https://prove2.me/submissions/416a2b5d-5608-4f0f-bdb6-5c1d0a7fdc87

import Mathlib
import Definitions.hex_5f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSBArgs
import Definitions.hex_92.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridMovedTensorBoundedSupportLocallyConstantStatement
import Definitions.hex_64.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorDependsBelowAndSmallTranslationInvariaStatement
import Definitions.hex_e0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorSupportBoundedByUniformizerPowStatement
import Definitions.hex_d9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorVanishesUnlessLastRowBoundedStatement
import Definitions.hex_de.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetCosetRepsBoundedHalfPointsStatement
import Definitions.hex_ef.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorSmallCosetHalfIsSchwartzBruhatStatement
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Theorems.hex_20.hex_b5.Thm_GlobalTheory_FunObj_val_pow_anti
import Theorems.hex_06.hex_90.Thm_GlobalTheory_FunObj_val_inv_pow_mono
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_49.hex_ea.Thm_GlobalTheory_FunObj_FlatSupp_val_inv_pow_mono
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.FunObj
namespace IsSBArgs
theorem _root_.solution {G : Grid k} {ϖ : kˣ} (hϖ : IsUnif ϖ) {n n' : ℕ} (h : n ≤ n') {F : ColArgs G → RowArgs G → ℂ}
    (hF : IsSBArgs G ϖ n F) : IsSBArgs G ϖ n' F :=
  ⟨hF.dep, fun x y a b ha hb => hF.per x y a b (fun j hj r s => (ha j hj r s).trans (val_pow_anti hϖ h))
      (fun i hi r s => (hb i hi r s).trans (val_pow_anti hϖ h)),
    fun x y hxy => ⟨fun j hj r s => ((hF.supp x y hxy).1 j hj r s).trans (val_inv_pow_mono hϖ h),
      fun i hi r s => ((hF.supp x y hxy).2 i hi r s).trans (val_inv_pow_mono hϖ h)⟩⟩
end IsSBArgs
end GlobalTheory.FunObj
