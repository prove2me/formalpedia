-- Prove2me | Theorems.hex_17.hex_8a.Thm_GlobalTheory_UnipCT_setIntegral_conj_levi_of_unip_invariant
-- name    : GlobalTheory.UnipCT.setIntegral_conj_levi_of_unip_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:27:55.640516+00:00
-- url     : https://prove2.me/theorems/178aea01-6717-5529-aaf8-5beeed27d0e3
-- title:
--   Unip CT: set Integral conj levi of unip invariant
-- statement:
--   The Unip CT construction uses the set Integral conj levi of unip invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviConstantTermIntegral.lean#L22-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviConstantTermIntegral.lean#L22-L90

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_4c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingIntegral
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConstantTermIntegral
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
open GlobalTheory.ThK.DescB
noncomputable section
open GlobalTheory GlobalTheory.UnipCT

theorem GlobalTheory.UnipCT.setIntegral_conj_levi_of_unip_invariant : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n n₁ : ℕ)
    (W : Spc F E n) (W₁ : Spc F E n₁) (H : Plane E n n₁) (γ : UA σ W₁.J) (m : UA σ W.J),
    m ∈ ratU σ W.J → IsLevi H 1 γ m → ∀ Φ : UA σ W.J → ℂ,
    (∀ δ ∈ ratU σ W.J ⊓ unip σ W H, ∀ u ∈ unip σ W H, Φ (δ * u) = Φ u) →
    ∀ (μ : Measure (unip σ W H)) (𝓕 : Set (unip σ W H)), μ.IsHaarMeasure →
      IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H)) 𝓕 μ → μ 𝓕 = 1 →
      ∫ u in 𝓕, Φ (m * u.1 * m⁻¹) ∂μ = ∫ u in 𝓕, Φ u.1 ∂μ := by sorry
