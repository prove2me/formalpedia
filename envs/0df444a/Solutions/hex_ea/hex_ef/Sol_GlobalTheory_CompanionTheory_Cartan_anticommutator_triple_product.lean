-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Cartan.anticommutator_triple_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:55:29.839043+00:00
-- url     : https://prove2.me/submissions/aba5b981-51cf-4abe-896d-c3e4135372a4

import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_fb.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BoundaryCreationAnticommutator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Cartan
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.Cartan
theorem _root_.solution {R : Type*} [Ring R] (K Aj Ai C d₁ d₂ : R) (h₁ : Ai * C + C * Ai = d₁)
    (h₂ : Aj * C + C * Aj = d₂) (h₃ : K * C + C * K = 0) :
    K * Aj * Ai * C + C * (K * Aj * Ai) = K * Aj * d₁ - K * d₂ * Ai := by
  subst h₁ h₂
  have h : C * K = -(K * C) := eq_neg_of_add_eq_zero_right h₃
  have h' : C * (K * Aj * Ai) = -(K * C * Aj * Ai) := by
    rw [← mul_assoc, ← mul_assoc, h]; noncomm_ring
  rw [h']
  noncomm_ring
end GlobalTheory.CompanionTheory.Cartan
