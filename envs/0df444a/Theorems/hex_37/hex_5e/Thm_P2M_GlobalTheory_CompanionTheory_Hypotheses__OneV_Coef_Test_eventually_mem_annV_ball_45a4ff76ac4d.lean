-- Prove2me | Theorems.hex_37.hex_5e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_eventually_mem_annV_ball_45a4ff76ac4d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_eventually_mem_annV_ball_45a4ff76ac4d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:17.799413+00:00
-- url     : https://prove2.me/theorems/375e14db-7028-54bc-9730-52930a725e80
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test eventually mem ann V ball 45a4ff76ac4d: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test eventually mem ann V ball 45a4ff
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test eventually mem ann V ball 45a4ff76ac4d construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test eventually mem ann V ball 45a4ff76ac4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteAdeleBoxMeasureProduct.lean#L12-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteAdeleBoxMeasureProduct.lean#L12-L33

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_42.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteAdeleBoxMeasureProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test
open scoped TensorProduct ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_eventually_mem_annV_ball_45a4ff76ac4d : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → ∀ (v : HeightOneSpectrum (𝓞 F)) (t : Fv F v), ∀ᶠ k : ℕ in Filter.atTop, t ∈ annV ψ v (GlobalTheory.CompanionTheory.SW.PiV.ball v (-(k : ℤ)) : Set (Fv F v)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«eventually_mem_annV_ball» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_eventually_mem_annV_ball_45a4ff76ac4d
