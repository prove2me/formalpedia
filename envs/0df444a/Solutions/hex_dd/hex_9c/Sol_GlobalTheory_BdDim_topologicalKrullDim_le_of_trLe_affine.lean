-- Prove2me | solution 1 for GlobalTheory.BdDim.topologicalKrullDim_le_of_trLe_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:02:56.831109+00:00
-- url     : https://prove2.me/submissions/76dc3295-1ecd-4f98-8834-f0c685263c52

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_80.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimQuotientLeOfMinimalPrimes
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_fd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosedLeOfTranscendenceBound
import Theorems.hex_3e.hex_f3.Thm_GlobalTheory_BdDim_TrLe_ringKrullDim_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_cd.hex_be.Thm_GlobalTheory_IntFiniteTypeDim_ringKrullDim_quotient_le_of_minimalPrimes
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim
namespace GlobalTheory.BdDim
theorem _root_.solution {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    {S : Set (PrimeSpectrum A)} (hS : IsClosed S) {n : ℕ} (h : ∀ y ∈ S, TrLe y.asIdeal.ResidueField n) :
    topologicalKrullDim S ≤ (n + 1 : ℕ) := by
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal S).mp hS
  rw [topologicalKrullDim_eq_of_isEmbedding
    (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).isEmbedding
    (Z := PrimeSpectrum.zeroLocus (I : Set A))
    (by rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]),
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  refine IntFiniteTypeDim.ringKrullDim_quotient_le_of_minimalPrimes I _ fun P hP => ?_
  haveI := hP.1.1
  haveI : @Algebra.FiniteType ℤ (A ⧸ P) _ _ (Ring.toIntAlgebra _) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mk P).toIntAlgHom Ideal.Quotient.mk_surjective
  exact (h ⟨P, hP.1.1⟩ hP.1.2).ringKrullDim_le (algebraMap (A ⧸ P) P.ResidueField)
    (IsFractionRing.injective _ _)
end GlobalTheory.BdDim
