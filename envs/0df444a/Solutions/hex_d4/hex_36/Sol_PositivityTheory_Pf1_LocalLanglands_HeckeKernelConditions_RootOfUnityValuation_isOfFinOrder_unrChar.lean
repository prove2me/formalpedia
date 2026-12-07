-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation.isOfFinOrder_unrChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:48.932365+00:00
-- url     : https://prove2.me/submissions/9a9aa1e9-e0d0-4bff-8b49-04fc57d4f379

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_43.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Definitions.hex_c5.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LaurentMonomialEqOneOfCircle
import Definitions.hex_53.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondTwCircleOfRootsOfUnity
import Definitions.hex_78.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ExistsPowEqOneOfValuationEqOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9b.hex_ce.Thm_GlobalTheory_SmGL_unrChar_apply
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
open PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
namespace PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {α : ℂˣ} (hα : IsRoot α) : IsOfFinOrder (GlobalTheory.SmGL.unrChar k α) := by
  obtain ⟨n, hn, h1⟩ := hα
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, MonoidHom.ext fun y => ?_⟩
  rw [MonoidHom.pow_apply, GlobalTheory.SmGL.unrChar_apply, MonoidHom.one_apply, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, h1, one_zpow]
end PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
