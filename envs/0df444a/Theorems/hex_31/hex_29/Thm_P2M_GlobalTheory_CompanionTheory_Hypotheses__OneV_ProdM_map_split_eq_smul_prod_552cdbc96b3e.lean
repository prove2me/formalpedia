-- Prove2me | Theorems.hex_31.hex_29.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_ProdM_map_split_eq_smul_prod_552cdbc96b3e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_ProdM_map_split_eq_smul_prod_552cdbc96b3e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:08:38.344395+00:00
-- url     : https://prove2.me/theorems/3129a44d-1c12-59d1-87f6-86765bfa20eb
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Prod M map split eq smul prod 552cdbc96b3e: P2 M Global Theory Companion Theory Hypotheses  One V Prod M map split eq smul prod 552cdbc96b3e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Prod M map split eq smul prod 552cdbc96b3e construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Prod M map split eq smul prod 552cdbc96b3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdeleHaarProductDecomposition.lean#L27-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdeleHaarProductDecomposition.lean#L27-L46

import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_01.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdeleHaarProductDecomposition
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.ProdM

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_ProdM_map_split_eq_smul_prod_552cdbc96b3e : ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (m : Measure (ι → AF F)) (μ₁ : Measure (ι → Ainf F)) (μ₂ : Measure (ι → Af F)),
    m.IsAddHaarMeasure → μ₁.IsAddHaarMeasure → μ₂.IsAddHaarMeasure →
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      m.map (fun y : ι → AF F => ((fun i => (y i).1, fun i => (y i).2) : (ι → Ainf F) × (ι → Af F))) =
        c • μ₁.prod μ₂ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«ProdM».«map_split_eq_smul_prod» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_ProdM_map_split_eq_smul_prod_552cdbc96b3e
