-- Prove2me | Theorems.hex_31.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_infMat_inv_mul_65af37ebde90
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_infMat_inv_mul_65af37ebde90
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:02:19.053125+00:00
-- url     : https://prove2.me/theorems/31d1aab7-d2c0-565f-9884-1a757315ccb9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl inf Mat inv mul 65af37ebde90: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl inf Mat inv mul 65af37ebde90
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl inf Mat inv mul 65af37ebde90 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl inf Mat inv mul 65af37ebde90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FrameFamilyRightTranslate.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FrameFamilyRightTranslate.lean#L80-L86

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_98.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmMulRightOfIsCMExt
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightTranslateCommutesCenterAction
import Definitions.hex_7c.hex_05.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteDimensionalCoeffSpan_9d6393cb616e93e2
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_b8.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FrameFamilyRightTranslate
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Transl
variable {D : D7}
variable {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_infMat_inv_mul_65af37ebde90 (hθ : IsInfFam θ) (V : HSp D) (b : GA D V) (τ : D.what₂.Tau) :
    infMat D.sp.cm.sig V.gram (θ τ) b⁻¹ * infMat D.sp.cm.sig V.gram (θ τ) b = 1 ∧
      infMat D.sp.cm.sig V.gram (θ τ) b * infMat D.sp.cm.sig V.gram (θ τ) b⁻¹ = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Transl».«infMat_inv_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_infMat_inv_mul_65af37ebde90
