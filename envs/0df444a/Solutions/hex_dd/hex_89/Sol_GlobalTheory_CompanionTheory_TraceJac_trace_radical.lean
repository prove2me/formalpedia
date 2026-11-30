-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceJac.trace_radical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:34.117809+00:00
-- url     : https://prove2.me/submissions/08e68482-b884-457e-9e94-519c7f765725

import Mathlib
import Definitions.hex_be.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGoodPoly
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FaithfulIntegralClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac
variable {R F L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
include F
namespace GlobalTheory.CompanionTheory.TraceJac
theorem _root_.solution (π : R) (hπ : Irreducible π) (y z : integralClosure R L) (n : ℕ)
    (h : y ^ n = algebraMap R _ π * z) :
    ∃ r : R, algebraMap R F (π * r) = Algebra.trace F L (y : L) := by
  classical
  have h1 : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R F L]
    exact (algebraMap F L).injective.comp (IsFractionRing.injective R F)
  haveI : FaithfulSMul R L := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact h1
  haveI : Module.Finite R (integralClosure R L) := IsIntegralClosure.finite R F L (integralClosure R L)
  haveI : Module.Free R (integralClosure R L) := IsIntegralClosure.module_free R F L (integralClosure R L)
  haveI : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R L) (nonZeroDivisors R)) L :=
    IsIntegralClosure.isLocalization R F L (integralClosure R L)
  have htr : Algebra.trace F L (y : L) = algebraMap R F (Algebra.trace R (integralClosure R L) y) :=
    Algebra.trace_localization (Rₘ := F) (Sₘ := L) R (nonZeroDivisors R) y
  have hM : Algebra.leftMulMatrix (Module.Free.chooseBasis R (integralClosure R L)) y ^ n =
      π • Algebra.leftMulMatrix (Module.Free.chooseBasis R (integralClosure R L)) z := by
    rw [← map_pow, h, map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hπm : IsLocalRing.residue R π = 0 :=
    (IsLocalRing.residue_eq_zero_iff π).mpr (mem_nonunits_iff.mpr hπ.not_isUnit)
  have hnil : IsNilpotent ((Algebra.leftMulMatrix (Module.Free.chooseBasis R (integralClosure R L)) y).map
      (IsLocalRing.residue R)) := by
    refine ⟨n, ?_⟩
    have h2 := map_pow (IsLocalRing.residue R).mapMatrix
      (Algebra.leftMulMatrix (Module.Free.chooseBasis R (integralClosure R L)) y) n
    simp only [RingHom.mapMatrix_apply] at h2
    rw [← h2, hM]
    ext i j
    simp [hπm]
  have htrace0 : IsLocalRing.residue R
      (Matrix.trace (Algebra.leftMulMatrix (Module.Free.chooseBasis R (integralClosure R L)) y)) = 0 := by
    have h2 := Matrix.isNilpotent_trace_of_isNilpotent hnil
    have h3 : Matrix.trace ((Algebra.leftMulMatrix (Module.Free.chooseBasis R (integralClosure R L)) y).map
        (IsLocalRing.residue R)) = IsLocalRing.residue R
          (Matrix.trace (Algebra.leftMulMatrix (Module.Free.chooseBasis R (integralClosure R L)) y)) := by
      simp [Matrix.trace, map_sum]
    rw [← h3]
    exact h2.eq_zero
  have hmem := (IsLocalRing.residue_eq_zero_iff _).mp htrace0
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  refine ⟨r, ?_⟩
  rw [htr, Algebra.trace_eq_matrix_trace (Module.Free.chooseBasis R (integralClosure R L)), ← hr]
end GlobalTheory.CompanionTheory.TraceJac
