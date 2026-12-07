-- Prove2me | Theorems.hex_17.hex_9e.Thm_GlobalTheory_ConeRatPtMeas_aestronglyMeasurable_ratPt
-- name    : GlobalTheory.ConeRatPtMeas.aestronglyMeasurable_ratPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:56:05.394995+00:00
-- url     : https://prove2.me/theorems/179e13b8-2b20-5675-82cf-02880ce471c8
-- title:
--   Cone Rat Pt Meas: aestrongly Measurable rat Pt
-- statement:
--   The Cone Rat Pt Meas construction uses the aestrongly Measurable rat Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarMeasureUnfold.lean#L18-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarMeasureUnfold.lean#L18-L61

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralBound
import Definitions.hex_52.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigASchwartzEvalEqual
import Definitions.hex_7a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarMeasureUnfold
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeRatPtMeas
open GlobalTheory.ConeMeasV GlobalTheory.ConeMeasSmall GlobalTheory.ConeIdeleMeas

theorem GlobalTheory.ConeRatPtMeas.aestronglyMeasurable_ratPt : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → ∀ (K : Subgroup (UA σ G.V.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure → ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')), ∀ x : UA σ G₁.V.J × UA σ G₁.W.J,
      ∀ ξ : Fin b × Fin (b + a') → F, AEStronglyMeasurable (fun p : K × (AE F E)ˣ =>
        om₁ x (e (G.M.co.rho B.ψ (shiftA H H' p.2) (om (p.1.1, 1) Ψ))) (fun i => algebraMap F (AF F) (ξ i))) (μK.prod μ) := by sorry
