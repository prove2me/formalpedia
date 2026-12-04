-- Prove2me | Theorems.hex_37.hex_ad.Thm_GlobalTheory_DefTransfer_Glob_exists_ring
-- name    : GlobalTheory.DefTransfer.Glob.exists_ring
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:29:43.727058+00:00
-- url     : https://prove2.me/theorems/37adb304-97bb-5f15-9a86-92e623ffc1d7
-- title:
--   Glob: exists ring
-- statement:
--   The Glob construction uses the exists ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoDefiniteUnitaryAdelicUnitaryGroup.lean#L90-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoDefiniteUnitaryAdelicUnitaryGroup.lean#L90-L159

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_b2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_QuotientMeasureEqChosenProbability
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_ab.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoDefiniteUnitaryAdelicUnitaryGroup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefTransfer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefTransfer GlobalTheory.DefTransfer.Glob
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
local notation "F₀" => maximalRealSubfield E

theorem GlobalTheory.DefTransfer.Glob.exists_ring : ∃ (ψ : Ad E ≃+* AF F₀ ⊗[F₀] E) (Θ : Ainf F₀ ⊗[F₀] E ≃+* Cinf E),
    Continuous ψ ∧ Continuous ψ.symm ∧ (∀ x : E, ψ (algebraMap E (Ad E) x) = inclR (AF F₀) x) ∧
    (∀ a, ψ (conjAd E a) = Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F₀) (IsCMField.complexConj E : E →ₐ[F₀] E) (ψ a)) ∧
    (∀ a, Algebra.TensorProduct.map (sndA F₀) (AlgHom.id F₀ E) (ψ a) = (GlobalTheory.LFun.finAdEquiv F₀ E).symm (pFin E a)) ∧
    (∀ a, Algebra.TensorProduct.map (fstA F₀) (AlgHom.id F₀ E) (ψ a) = Θ.symm (pInf E a)) ∧
    ∀ τ θ, IsInfEmb τ θ → ∀ z, θ z = coord τ (Θ z) := by sorry
