-- Prove2me | solution 1 for GlobalTheory.setIntegral_mul_right_eq_of_fundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:29:06.686481+00:00
-- url     : https://prove2.me/submissions/55f18eda-1711-4b1c-8bfa-d380dcec3c3d

import Mathlib
import Definitions.hex_ae.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainLineDerivativeIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
namespace GlobalTheory
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (Γ : Subgroup G) [Countable Γ] (D : Set G)
    (hD : IsFundamentalDomain Γ D μ) (f : G → ℂ) (hf : ∀ δ ∈ Γ, ∀ g, f (δ * g) = f g) (a : G) :
    ∫ g in D, f (g * a) ∂μ = ∫ g in D, f g ∂μ := by
  have hD' : IsFundamentalDomain Γ ((MulOpposite.op a) • D) μ := hD.smul_of_comm _
  have himg : (MulOpposite.op a) • D = (fun g => g * a) '' D := by
    ext x; simp only [Set.mem_smul_set, Set.mem_image, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  rw [himg] at hD'
  rw [← (measurePreserving_mul_right μ a).setIntegral_image_emb
    (MeasurableEquiv.mulRight a).measurableEmbedding f D]
  exact hD'.setIntegral_eq hD (fun δ x => by rw [Subgroup.smul_def, smul_eq_mul]; exact hf δ δ.2 x)
end GlobalTheory
