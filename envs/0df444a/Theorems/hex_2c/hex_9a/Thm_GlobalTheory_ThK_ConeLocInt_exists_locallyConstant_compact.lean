-- Prove2me | Theorems.hex_2c.hex_9a.Thm_GlobalTheory_ThK_ConeLocInt_exists_locallyConstant_compact
-- name    : GlobalTheory.ThK.ConeLocInt.exists_locallyConstant_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:42:03.942832+00:00
-- url     : https://prove2.me/theorems/2c9ac426-6d87-5a14-a984-d1d35d393edd
-- title:
--   Cone Loc Int: exists locally Constant compact
-- statement:
--   The Cone Loc Int construction uses the exists locally Constant compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEvaluationLocal.lean#L157-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAEvaluationLocal.lean#L157-L209

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_d0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingModelsCompatibleEval
import Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerActionLocallyConstant
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompactStatement
import Definitions.hex_ca.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationLocal
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeLocInt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open scoped GlobalTheory.VacAny

theorem GlobalTheory.ThK.ConeLocInt.exists_locallyConstant_compact {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {B : Base F E} (hB : B.IsGood σ)
    (M : Model σ X W) (hJ : ∀ i j, σ (W.J j i) = -W.J i j) (H : Plane E n n₁) (H' : Plane E d d₁)
    (hH : form σ X.J H.x H.y = 1) (hH' : form σ W.J H'.x H'.y = 1) (v : Pl F) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (ev : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] Y)
    (hinv : ∀ u ∈ iso0 (F := F) n H', At (evFin F v) u → ∀ φ ∈ SB (Fin n × Fin d → Fv F v),
      ev (locOp v (M.co.rho B.ψ u) φ) = ev φ)
    {ψ : (Fin n × Fin d → Fv F v) → ℂ} (hψ : ψ ∈ SB (Fin n × Fin d → Fv F v)) :
    ∃ (g : (Fv F v ⊗[F] E) → Y) (C : Set (Fv F v ⊗[F] E)), IsLocallyConstant g ∧ IsCompact C ∧
      ∀ l : (AE F E)ˣ, ev (locOp v (M.co.rho B.ψ (partFin v (shiftA H H' l))) ψ) = g (compFin F E v l) ∧
        (compFin F E v l ∉ C → g (compFin F E v l) = 0) := by sorry
