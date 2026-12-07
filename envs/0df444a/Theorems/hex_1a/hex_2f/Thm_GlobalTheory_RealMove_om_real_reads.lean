-- Prove2me | Theorems.hex_1a.hex_2f.Thm_GlobalTheory_RealMove_om_real_reads
-- name    : GlobalTheory.RealMove.om_real_reads
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:43.511681+00:00
-- url     : https://prove2.me/theorems/1a2f3c76-1cef-5864-8eaf-1806bdd2fb7b
-- title:
--   Real Move: om real reads
-- statement:
--   The Real Move construction uses the om real reads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationRealMovesFrameDetChar.lean#L49-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationRealMovesFrameDetChar.lean#L49-L123

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_99.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulConjSelf
import Definitions.hex_b3.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompAtMtMul
import Definitions.hex_1e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrameStatement
import Definitions.hex_8a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerThetaFunctionsReadingTestFunctionFramesStatement
import Definitions.hex_02.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumCompactVacuumReadsDetCharacterStatement
import Definitions.hex_52.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalFrameReadingEqConjugateDatumThetaStatement
import Definitions.hex_96.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionTranslatesThetaByUnitScalar
import Definitions.hex_94.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionFundamentalDomainInnerProductBasic
import Definitions.hex_ca.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationRealMovesFrameDetChar
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RealMove

theorem GlobalTheory.RealMove.om_real_reads : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), IsPair ψ θ V W χV χW om → ∀ mu : GA D W → ℂ, Formalism.L2.Pj.MuVal W χV mu → ∀ (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsMod W hr X → IsSympl X bas → ∀ (x : Frame X.Ψ r), IsONFr X x → ∀ (f : WO V W → ℂ) (φ : TF V.rank g), IsThetaFunO ψ V W f → Reads θ V W hr X bas idx f φ x → ∀ u ∈ GinfC W, Reads θ V W hr X bas idx (om (1, u) f) (mu u • φ) (frMove θ W hr X u x) := by sorry
