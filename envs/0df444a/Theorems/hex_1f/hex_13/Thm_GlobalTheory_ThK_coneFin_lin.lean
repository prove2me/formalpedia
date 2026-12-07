-- Prove2me | Theorems.hex_1f.hex_13.Thm_GlobalTheory_ThK_coneFin_lin
-- name    : GlobalTheory.ThK.coneFin_lin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:12.489628+00:00
-- url     : https://prove2.me/theorems/1f130973-de72-5c6e-9105-ddb17ecf9339
-- title:
--   Th K: cone Fin lin
-- statement:
--   The Th K construction uses the cone Fin lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCompactIsOpenUnitsAt.lean#L578-L594
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCompactIsOpenUnitsAt.lean#L578-L594

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsRhoOfAtInf
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d}
variable (B : Base F E) (M : Model σ X W) (om : Rep σ X W)
variable (v : Pl F) (ev : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Fin n₁ × Fin d₁ → Fv F v) → ℂ)
  (K : Subgroup (UA σ X.J)) (μK : Measure (KAt K (evFin F v))) (μ : Measure (idelesAt E (evFin F v)))
  (u : (AE F E)ˣ → Matrix (Fin n) (Fin d) (AE F E)) (ν : Chr F E) (z : ℕ)
variable {B M om v ev K μK μ u ν z}

theorem GlobalTheory.ThK.coneFin_lin (hψ : Continuous B.ψ)
    (hk : ∀ k ∈ KAt K (evFin F v), ∀ φ ∈ SB (Fin n × Fin d → Fv F v),
      ∃ φ₁, φ₁ ∈ SB (Fin n × Fin d → Fv F v) ∧ Acts (evFin F v) (om (k, 1)) φ φ₁)
    (a b : ℂ) {φ φ' : (Fin n × Fin d → Fv F v) → ℂ} (hφ : φ ∈ SB (Fin n × Fin d → Fv F v))
    (hφ' : φ' ∈ SB (Fin n × Fin d → Fv F v)) (y : Fin n₁ × Fin d₁ → Fv F v)
    (h1 : ∀ k : KAt K (evFin F v), Integrable (fun l : idelesAt E (evFin F v) => coneFinInt B M om v ev u ν z φ k.1 l.1 y) μ)
    (h1' : ∀ k : KAt K (evFin F v), Integrable (fun l : idelesAt E (evFin F v) => coneFinInt B M om v ev u ν z φ' k.1 l.1 y) μ)
    (h2 : Integrable (fun k : KAt K (evFin F v) => ∫ l, coneFinInt B M om v ev u ν z φ k.1 l.1 y ∂μ) μK)
    (h2' : Integrable (fun k : KAt K (evFin F v) => ∫ l, coneFinInt B M om v ev u ν z φ' k.1 l.1 y ∂μ) μK) :
    coneFin B M om v ev K μK μ u ν z (a • φ + b • φ') y =
      a * coneFin B M om v ev K μK μ u ν z φ y + b * coneFin B M om v ev K μK μ u ν z φ' y := by sorry
