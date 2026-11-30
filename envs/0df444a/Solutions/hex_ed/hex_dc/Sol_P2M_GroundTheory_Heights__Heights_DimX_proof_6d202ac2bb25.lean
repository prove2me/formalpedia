-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DimX_proof_6d202ac2bb25
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:41.904284+00:00
-- url     : https://prove2.me/submissions/8c608de1-2ef4-4e35-b53e-144295ed50fd

import Mathlib
import Definitions.hex_89.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsDimX
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_b2.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RingKrullDimLocalizationInt
import Theorems.hex_6b.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_DimX_ringKrullDim_localization_int_a550e8f93e51
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Algebra MvPolynomial TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar)
namespace GroundTheory.Heights₂.Heights
namespace DimX
theorem _root_.solution : DimX.Statement := by
  intro K _ ι _ P n hP
  obtain ⟨-, ⟨hPp, -, -⟩, hhor, hdim⟩ := hP
  have := hPp

  have hinj : Function.Injective (algebraMap ℤ (MRing ι ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hm' : m ∈ P.comap (C : ℤ →+* MRing ι) := by
      rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← hm]
      exact congrArg (fun f : ℤ →+* MRing ι ⧸ P => f m)
        (RingHom.ext_int ((Ideal.Quotient.mk P).comp C) (algebraMap ℤ (MRing ι ⧸ P)))
    rw [hhor, Ideal.mem_bot] at hm'
    exact hm'

  have : Algebra.FiniteType ℤ (MRing ι ⧸ P) :=
    .of_surjective (Ideal.Quotient.mkₐ ℤ P) (Ideal.Quotient.mkₐ_surjective ℤ P)
  have hfin : trdeg ℤ (MRing ι ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.mp hfin
  have hB := IntDomainDim.proof (MRing ι ⧸ P) hinj
  rw [ht, Cardinal.toENat_nat, hdim] at hB
  have htn : t = n + Fintype.card K := by
    have h1 : ((n + 1 + Fintype.card K : ℕ) : WithBot ℕ∞) = ((t + 1 : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast hB
    have h2 : n + 1 + Fintype.card K = t + 1 := by exact_mod_cast h1
    omega
  rw [← htn]
  exact DimX.ringKrullDim_localization_int (MRing ι ⧸ P) hinj t ht
end DimX
end GroundTheory.Heights₂.Heights
