-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.qdet_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:44:42.862851+00:00
-- url     : https://prove2.me/submissions/025cc6b5-9378-43b0-99f5-9de61bf4ecac

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_37.hex_0b.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isPol_qdet
import Theorems.hex_eb.hex_07.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsPol_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism.REAL (GlRel qdet qminor Tm)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.BackProof
variable {M : Type} [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.CompanionTheory.RgExhHecke.BackProof
theorem _root_.solution {n : ℕ} (E : Fin n → Fin n → Module.End ℂ M) (g : ℂ[X]) (v : M) (u₀ : ℂ)
    (h : ∀ u, u ≠ u₀ → qdet E u v = g.eval u • v) : qdet E u₀ v = g.eval u₀ • v := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  obtain ⟨q, hq⟩ := (isPol_qdet E).scalar v φ
  have e : q = g * C (φ v) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Set.Infinite.mono ?_ (Set.finite_singleton u₀).infinite_compl)
    intro u hu
    have := h u hu
    simp only [Set.mem_setOf_eq, eval_mul, eval_C]
    rw [← hq, this, map_smul, smul_eq_mul]
  rw [map_sub, hq, map_smul, e, eval_mul, eval_C, smul_eq_mul, sub_self]
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
