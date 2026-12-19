-- Prove2me | Theorems.hex_12.hex_92.Thm_GlobalTheory_ConeSmallMidJB_ctMid_unfold
-- name    : GlobalTheory.ConeSmallMidJB.ctMid_unfold
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T13:14:31.707742+00:00
-- url     : https://prove2.me/theorems/1292f0d7-b1de-5200-b614-fe003281333b
-- title:
--   Cone Small Mid JB: ct Mid unfold
-- statement:
--   The Cone Small Mid JB construction uses the ct Mid unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIdelesHaarSecond.lean#L33-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIdelesHaarSecond.lean#L33-L177

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_80.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerPeriodCaseBThird
import Definitions.hex_17.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoundedHeightReduction
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_25.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarNonarchimedean
import Definitions.hex_79.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarArchimedeanStatement
import Definitions.hex_c7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainUnipotentStatement
import Definitions.hex_bd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleCompatibilityStatement
import Definitions.hex_3b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleIntegralEqualityStatement
import Definitions.hex_ee.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeriesRepresentativesSumStatement
import Definitions.hex_8a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeriesLocallyUniformStatement
import Definitions.hex_11.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDoubleSeriesInterchangeStatement
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConstantTermIntegralStatement
import Definitions.hex_cf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleLocalIdentity
import Definitions.hex_bd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarSecond
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallMidJB

theorem GlobalTheory.ConeSmallMidJB.ctMid_unfold : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ (K : Subgroup (UA σ G.V'.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ),
    IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ (V : Spc F E a) (V' : Spc F E b) (W₁' : Spc F E (a + b)), IsTriple B (reG G₁ V V' W₁') X om₁ om₁' →
    ∀ (e : ℕ) (W₂ : Spc F E e) (H₂ : Plane E (a + b) e) (i₀ i₁ : ℕ), H₂.IsAdapted σ B (reG G₁ V V' W₁').W W₂ i₀ i₁ → ∀ emb : UA σ G₁.W.J → UA σ G.W.J, (∀ h₁, IsLevi H' 1 h₁ (emb h₁)) →
    ∀ w : UA σ G.W.J, IsSwap H' H₂ w → ∀ nn : AE F E → UA σ G.W.J, IsShear H' H₂ nn →
    ∃ s₁ : ℝ, ∀ T : Set (UA σ G.W.J), GlobalTheory.ConeSmallCT.IsReps T H'.x → ∀ s : ℂ, s₁ < s.re →
      GlobalTheory.ConeSmallCT.LocUnifSum (GlobalTheory.ConeSmall.coneI B G G₁ H H' e' K μK μ X.ν om' om₁' Φ' (s + ((a : ℂ) + 1) / 2)) T →
      ∀ Gf : UA σ G.W.J → ℂ, (∀ g, IsCT H₂ (fun h₁ => (GlobalTheory.ConeSmall.coneI B G G₁ H H' e' K μK μ X.ν om' om₁' Φ' (s + ((a : ℂ) + 1) / 2)) (emb h₁ * g)) (fun h₁ => Gf (emb h₁ * g))) →
      ∃ (T₁ : Set (UA σ G₁.W.J)) (κ : ℂ) (ν : @Measure (AE F E) (borel _)), @Measure.IsAddHaarMeasure _ _ _ (borel _) ν ∧
        IsCT H' (GlobalTheory.ConeSmallSer.partSum (GlobalTheory.ConeSmall.coneI B G G₁ H H' e' K μK μ X.ν om' om₁' Φ' (s + ((a : ℂ) + 1) / 2)) (GlobalTheory.ConeSmallSer.midSet H'.x T))
          (fun h => κ * ∑' γ : T₁, ∫ c, Gf (w * nn c * emb γ.1 * h) ∂ν) ∧
        (∀ h, Summable fun γ : T₁ => ‖∫ c, Gf (w * nn c * emb γ.1 * h) ∂ν‖) ∧
        ∀ h (γ : T₁), Integrable (fun c => Gf (w * nn c * emb γ.1 * h)) ν := by sorry
