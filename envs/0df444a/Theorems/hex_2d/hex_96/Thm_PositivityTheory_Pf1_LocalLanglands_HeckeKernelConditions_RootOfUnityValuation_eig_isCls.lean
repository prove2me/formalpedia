-- Prove2me | Theorems.hex_2d.hex_96.Thm_PositivityTheory_Pf1_LocalLanglands_HeckeKernelConditions_RootOfUnityValuation_eig_isCls
-- name    : PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation.eig_isCls
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:12.158675+00:00
-- url     : https://prove2.me/theorems/2d9643d1-f492-5301-bdfb-abcb92bb3920
-- title:
--   Root Of Unity Valuation: eig is Cls
-- statement:
--   The Root Of Unity Valuation construction uses the eig is Cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ExistsPowEqOneOfValuationEqOne.lean#L106-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ExistsPowEqOneOfValuationEqOne.lean#L106-L121

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_43.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Definitions.hex_c5.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LaurentMonomialEqOneOfCircle
import Definitions.hex_53.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondTwCircleOfRootsOfUnity
import Definitions.hex_78.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ExistsPowEqOneOfValuationEqOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
open PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
open GlobalTheory.WeilRestrict Polynomial
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
  {K L : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
  [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K L] [IsScalarTower K L Ω]
  {v : HeightOneSpectrum (𝓞 K)} {v' : HeightOneSpectrum (𝓞 L)}

theorem PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation.eig_isCls (h : IsPlaceOver A v) (h' : IsPlaceOver A v') {a : Weil h' →* (v'.adicCompletion L)ˣ}
    (χ φ : (v'.adicCompletion L)ˣ →* ℂˣ) (hφ : IsOfFinOrder φ) (z : ℂˣ)
    (hdec : ∀ (σ' : Weil h') (σ : Weil h), (∀ w : Ω, (σ : G K Ω) w = (σ' : G L Ω) w) →
      χ (a σ') = φ (a σ') * GlobalTheory.WeilDeligne.unrChar h z σ)
    (hs : IsSmooth (χ.comp a)) {y : WD h} (hy : Induces (WD.lpOfChar h' (χ.comp a) hs) y) (σ : Weil h) :
    ∀ μ ∈ y.eig σ, IsCls (deg σ) z μ := by sorry
