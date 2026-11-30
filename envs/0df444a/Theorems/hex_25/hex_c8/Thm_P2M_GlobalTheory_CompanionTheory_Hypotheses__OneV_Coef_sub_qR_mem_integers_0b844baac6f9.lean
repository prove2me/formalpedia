-- Prove2me | Theorems.hex_25.hex_c8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_sub_qR_mem_integers_0b844baac6f9
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_sub_qR_mem_integers_0b844baac6f9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:09:13.486321+00:00
-- url     : https://prove2.me/theorems/25c8dbae-a215-58ae-895e-91313d7dab0e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef sub q R mem integers 0b844baac6f9: P2 M Global Theory Companion Theory Hypotheses  One V Coef sub q R mem integers 0b844baac6f9
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef sub q R mem integers 0b844baac6f9 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef sub q R mem integers 0b844baac6f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SubQRMemIntegers.lean#L20-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SubQRMemIntegers.lean#L20-L59

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_f4.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittOEv
import Definitions.hex_d2.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SubQRMemIntegers
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef
open Formalism.L2.SG.LocVol Formalism.L2.SG.Pf.NcS.KfOrbPf Formalism.L2.SG.Pf.NcS.IntWittPf

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_sub_qR_mem_integers_0b844baac6f9 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
    ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (t : F),
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ X ∈ (latV b v : Set (Fin 1 → Fin M → Fv F v ⊗[F] E)),
        algebraMap F (Fv F v) t - qR (Fv F v) σ J (X 0) ∈ v.adicCompletionIntegers F := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«sub_qR_mem_integers» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_sub_qR_mem_integers_0b844baac6f9
