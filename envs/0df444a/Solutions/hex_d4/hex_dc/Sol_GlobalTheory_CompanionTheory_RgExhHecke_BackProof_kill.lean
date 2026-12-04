-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:24:55.460167+00:00
-- url     : https://prove2.me/submissions/4f2e5efe-2f6f-4466-b4d2-9340e621d074

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_37.hex_1f.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_commute_aeval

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
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.RgExhHecke.BackProof
theorem _root_.solution (T L : Module.End ℂ W) (P : ℂ[X]) (hP : P ≠ 0) (hT : aeval T P = 0) (hc : Commute T L) (a : ℂ)
    (hL : ∀ f ∈ T.maxGenEigenspace a, L f = 0) (f : W) (hf : f ∈ T.maxGenEigenspace a) (y : W)
    (hy : f = L y) : f = 0 := by
  obtain ⟨Q, hQ, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP a
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hf
  have hcop : IsCoprime ((X - C a) ^ k) Q :=
    IsCoprime.pow_left (((Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd).2 hnd)
  obtain ⟨A, B, hAB⟩ := hcop
  have e1 : aeval T (X - C a) = T - a • (1 : Module.End ℂ W) := by
    simp [Algebra.algebraMap_eq_smul_one]
  have hf2 : f = aeval T (B * Q) f := by
    have h1 := congrArg (fun p => aeval T p f) hAB
    simp only [map_add, map_mul, map_pow, e1, LinearMap.add_apply, Module.End.mul_apply, hk, map_zero,
      zero_add, map_one, Module.End.one_apply] at h1
    simpa [map_mul, Module.End.mul_apply] using h1.symm
  have hy' : aeval T (B * Q) y ∈ T.maxGenEigenspace a := by
    refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨rootMultiplicity a P, ?_⟩
    have h2 : aeval T ((X - C a) ^ rootMultiplicity a P * (B * Q)) = 0 := by
      have : (X - C a) ^ rootMultiplicity a P * (B * Q) = B * P := by
        conv_rhs => rw [hQ]
        ring
      rw [this, map_mul, hT, mul_zero]
    have h3 := LinearMap.congr_fun h2 y
    simpa only [map_mul, map_pow, e1, Module.End.mul_apply, LinearMap.zero_apply] using h3
  have h4 : aeval T (B * Q) (L y) = L (aeval T (B * Q) y) :=
    LinearMap.congr_fun (commute_aeval T L hc (B * Q)).eq y
  rw [hf2, hy, h4, hL _ hy']
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
