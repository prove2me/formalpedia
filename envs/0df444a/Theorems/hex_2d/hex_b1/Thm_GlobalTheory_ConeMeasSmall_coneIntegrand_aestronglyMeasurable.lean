-- Prove2me | Theorems.hex_2d.hex_b1.Thm_GlobalTheory_ConeMeasSmall_coneIntegrand_aestronglyMeasurable
-- name    : GlobalTheory.ConeMeasSmall.coneIntegrand_aestronglyMeasurable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:02:11.04865+00:00
-- url     : https://prove2.me/theorems/2db18c7d-f980-597b-ae52-05503ebaffe5
-- title:
--   Cone Meas Small: cone Integrand aestrongly Measurable
-- statement:
--   The Cone Meas Small construction uses the cone Integrand aestrongly Measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIntegralBound.lean#L222-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIntegralBound.lean#L222-L282

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Definitions.hex_99.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCharacterSeminormBound
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaTransformAdelicSchwartz
import Definitions.hex_fc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralBound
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
open GlobalTheory GlobalTheory.ConeMeasSmall
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.ConeMeasV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeMeasSmall.coneIntegrand_aestronglyMeasurable : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ (K : Subgroup (UA σ G.V'.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ),
    IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ h, AEStronglyMeasurable (fun p : K × (AE F E)ˣ =>
      G₁.M'.I om₁' (e' (G.M'.co.rho B.ψ (shiftB σ H H' p.2) (om' (p.1.1, h) Φ'))) 1) (μK.prod μ) := by sorry
