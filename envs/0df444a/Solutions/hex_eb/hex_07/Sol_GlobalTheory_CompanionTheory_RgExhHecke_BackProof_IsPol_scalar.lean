-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.IsPol.scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:50:38.972972+00:00
-- url     : https://prove2.me/submissions/d6eefe56-f1ae-44fe-9176-6d6a0445393f

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward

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
namespace IsPol
theorem _root_.solution {F : ℂ → Module.End ℂ M} (h : IsPol F) (v : M) (φ : Module.Dual ℂ M) :
    ∃ q : ℂ[X], ∀ x, φ (F x v) = q.eval x := by
  obtain ⟨p, hp⟩ := h
  refine ⟨∑ i ∈ range (p.natDegree + 1), C (φ (p.coeff i v)) * X ^ i, fun x => ?_⟩
  have e : ∀ i, (p.coeff i * (algebraMap ℂ (Module.End ℂ M) x) ^ i) v = x ^ i • (p.coeff i v) := by
    intro i
    rw [← map_pow, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul]
  rw [hp, eval₂_eq_sum_range, LinearMap.sum_apply, map_sum, eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RingHom.id_apply, e, map_smul, smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
end IsPol
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
