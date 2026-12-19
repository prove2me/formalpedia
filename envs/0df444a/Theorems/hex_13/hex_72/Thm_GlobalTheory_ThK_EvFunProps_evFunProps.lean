-- Prove2me | Theorems.hex_13.hex_72.Thm_GlobalTheory_ThK_EvFunProps_evFunProps
-- name    : GlobalTheory.ThK.EvFunProps.evFunProps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:21:01.971113+00:00
-- url     : https://prove2.me/theorems/1372544b-d15e-5880-a853-751062eb9dfa
-- title:
--   Ev Fun Props: ev Fun Props
-- statement:
--   The Ev Fun Props construction uses the ev Fun Props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalEigenTriples.lean#L50-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalEigenTriples.lean#L50-L109

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_ab.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPublished
import Definitions.hex_57.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalInvarianceFirstOfPrintsStatement
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_2a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesIsotropicVectorStatement
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalEigenTriples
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvFunProps

theorem GlobalTheory.ThK.EvFunProps.evFunProps : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ ei ev, IsLocPart G.M G₁.M e ei ev →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (v : Pl F) (l : ((Fin b × Fin (b + a') → Fv F v) → ℂ) →ₗ[ℂ] ℂ),
      (∀ g₀ ∈ UAt σ G₁.V (evFin F v), ∀ ψ ∈ SB (Fin b × Fin (b + a') → Fv F v), l (locOp v (om₁ (g₀, 1)) ψ) = l ψ) →
      ∀ φ ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → Fv F v),
        (∀ q ∈ UAt σ G.V (evFin F v), mat q *ᵥ incV F H.x = incV F H.x → ∀ x ∈ UAt σ G.V (evFin F v),
          coneEvFun B G H H' om v (ev v) l φ (q * x) = coneEvFun B G H H' om v (ev v) l φ x) ∧
        (∀ g ∈ UAt σ G.V (evFin F v), ∀ x ∈ UAt σ G.V (evFin F v),
          coneEvFun B G H H' om v (ev v) l (locOp v (om (g, 1)) φ) x = coneEvFun B G H H' om v (ev v) l φ (x * g)) ∧
        Continuous (fun x : UAtSub σ G.V (evFin F v) => coneEvFun B G H H' om v (ev v) l φ x.1) := by sorry
