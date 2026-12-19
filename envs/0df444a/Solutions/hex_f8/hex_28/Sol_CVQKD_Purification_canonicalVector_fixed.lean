-- Prove2me | solution 1 for CVQKD.Purification.canonicalVector_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:24:08.738377+00:00
-- url     : https://prove2.me/submissions/e729490a-3c2c-411c-ace0-85af4e97b93b

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra
import Definitions.hex_89.hex_c8.Def_CVQKD_Invariant_PolynomialGeneration
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_f8.hex_d4.Def_CVQKD_Purification_HaarMeasure
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_1d.hex_bb.Def_CVQKD_Purification_TensorAction
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_b0.hex_63.Thm_CVQKD_Purification_canonicalMatrix_unitary_invariant
import Theorems.hex_1e.hex_14.Thm_CVQKD_Purification_haarTwirl_invariant
import Theorems.hex_bb.hex_ba.Thm_CVQKD_Purification_haarTwirl_positive
import Theorems.hex_47.hex_7e.Thm_CVQKD_Purification_physical_vec_covariance

noncomputable section

section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution CVQKD.Operator Matrix

private theorem physicalTwirl_posSemidef (n K : ℕ)
    {rho : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hrho : rho.PosSemidef) :
    (physicalTwirl n K rho).PosSemidef :=
  haarTwirl_positive _ _ (continuous_abCutoffRepresentation n K) hrho

private theorem physicalTwirl_invariant (n K : ℕ) (U : ModeUnitary n)
    (rho : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    (abCutoffRepresentation n K U).val * physicalTwirl n K rho *
      (abCutoffRepresentation n K U).valᴴ = physicalTwirl n K rho :=
  haarTwirl_invariant _ _ (continuous_abCutoffRepresentation n K) U rho
end CVQKD.Purification
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution CVQKD.Operator Matrix

theorem solution (n K : ℕ)
    {rho : Matrix (ABIndex n K) (ABIndex n K) ℂ} (hrho : rho.PosSemidef) (U : ModeUnitary n) :
    passiveAction n U (canonicalVector n K rho) = canonicalVector n K rho := by
  rw [canonicalVector, physical_vec_covariance,
    canonicalMatrix_unitary_invariant (physicalTwirl_posSemidef n K hrho)
      (abCutoffRepresentation n K U) (physicalTwirl_invariant n K U rho)]
