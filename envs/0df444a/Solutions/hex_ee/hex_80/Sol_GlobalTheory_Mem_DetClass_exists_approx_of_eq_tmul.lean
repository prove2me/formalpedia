-- Prove2me | solution 1 for GlobalTheory.Mem.DetClass.exists_approx_of_eq_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:50:48.463607+00:00
-- url     : https://prove2.me/submissions/2f0152da-1db4-4c5c-9705-4b94fcb327cc

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_AdLat_strong_approximation_mod_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.L2.DIV (AfE RInt h90 U1 conjId)
open Formalism.UG (sigR)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DetClass
variable {L : Type} [Field L] [NumberField L]
variable {F : Type} [Field F] [NumberField F] [Algebra F L]
namespace GlobalTheory.Mem.DetClass
theorem _root_.solution (ι : AfE F L ≃+* FiniteAdeleRing (𝓞 L) L)
    (h1 : ∀ x : L, ι (x ⊗ₜ[F] 1) = algebraMap L _ x)
    (h2 : ∀ z, z ∈ RInt F L ↔ ∀ Q : HeightOneSpectrum (𝓞 L), Valued.v (ι z Q) ≤ 1)
    (a : Ideles L) (t : FiniteAdeleRing (𝓞 F) F)
    (ha : (a : AdeleRing (𝓞 L) L).2 = ι (1 ⊗ₜ[F] t)) (N : ℕ) (hN : 0 < N) :
    ∃ k : F, ∀ P, Valued.v (compAt P a - algebraMap L _ (algebraMap F L k)) ≤
      Valued.v (N : P.adicCompletion L) := by
  obtain ⟨k, r, hr, rfl⟩ := (GlobalTheory.AdLat.strong_approximation_mod_nat F N hN).1 t
  refine ⟨k, fun P => ?_⟩
  have hr' : (1 : L) ⊗ₜ[F] r ∈ RInt F L := Subring.subset_closure (Or.inr ⟨⟨r, hr⟩, rfl⟩)
  have e : (a : AdeleRing (𝓞 L) L).2 = algebraMap L _ (algebraMap F L k) +
      (N : FiniteAdeleRing (𝓞 L) L) * ι (1 ⊗ₜ[F] r) := by
    rw [ha, TensorProduct.tmul_add, map_add, TensorProduct.tmul_smul, map_nsmul, nsmul_eq_mul, ← h1,
      Algebra.algebraMap_eq_smul_one k, Algebra.algebraMap_eq_smul_one k, TensorProduct.smul_tmul]
  have e2 : compAt P a = algebraMap L (P.adicCompletion L) (algebraMap F L k) +
      (N : P.adicCompletion L) * ι (1 ⊗ₜ[F] r) P := by
    change (a : AdeleRing (𝓞 L) L).2 P = _
    rw [e]
    rfl
  rw [e2, add_sub_cancel_left, map_mul]
  exact mul_le_of_le_one_right' ((h2 _).1 hr' P)
end GlobalTheory.Mem.DetClass
