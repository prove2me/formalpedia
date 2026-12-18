-- Prove2me | Theorems.hex_13.hex_1b.Thm_GlobalTheory_ThK_LemF_coneFinInt_finSum
-- name    : GlobalTheory.ThK.LemF.coneFinInt_finSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:45:12.38016+00:00
-- url     : https://prove2.me/theorems/131bcf70-9793-549c-ad4c-5bca3d1ffd8c
-- title:
--   Lem F: cone Fin Int fin Sum
-- statement:
--   The Lem F construction uses the cone Fin Int fin Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartStabilizer.lean#L17-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartStabilizer.lean#L17-L158

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_cd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyConstantStatement
import Definitions.hex_e4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorIdeleConstantStatement
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartPlaceStatement
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompactStatement
import Definitions.hex_8f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizer
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF

theorem GlobalTheory.ThK.LemF.coneFinInt_finSum : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ ei' ev', IsLocPart G.M' G₁.M' e' ei' ev' →
    ∀ (K : Subgroup (UA σ G.V'.J)), IsStab B K → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (v : Pl F) (μK : Measure (KAt K (evFin F v))) (μ : Measure (idelesAt E (evFin F v))), μK.IsHaarMeasure →
      μ.IsHaarMeasure → ∀ z : ℕ, 1 ≤ z → ∀ φ ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v),
      ∃ (N : ℕ) (f : Fin N → (Fin b × Fin (a + b) → Fv F v) → ℂ) (c : Fin N → KAt K (evFin F v) → idelesAt E (evFin F v) → ℂ),
        (∀ i, f i ∈ SB (Fin b × Fin (a + b) → Fv F v)) ∧ (∀ i k, Integrable (c i k) μ) ∧
        (∀ i, Integrable (fun k => ∫ l, c i k l ∂μ) μK) ∧
        ∀ k l y, coneFinInt B G.M' om' v (ev' v) (shiftB σ H H') X.ν z φ k.1 l.1 y = ∑ i, c i k l * f i y := by sorry
