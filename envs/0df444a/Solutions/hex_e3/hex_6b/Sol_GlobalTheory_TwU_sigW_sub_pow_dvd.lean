-- Prove2me | solution 1 for GlobalTheory.TwU.sigW_sub_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:35:35.747486+00:00
-- url     : https://prove2.me/submissions/2d45e2e9-9c55-4fa9-9e84-02adad5904ac

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2e.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WittUnramified_GhostComponentG
import Definitions.hex_7f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyCoefficientFieldEmbeddingPadicComplexStatement
import Definitions.hex_2c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemRangeWittAlgClosureOfBoundedRingHomStatement
import Definitions.hex_11.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingHomWittAlgClosureEqOfCongrModPrimeStatement
import Definitions.hex_3f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SigWSubPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU
variable {p : ℕ} [Fact p.Prime]
theorem solution (y : Formalism.L2.G.Pend.WW p) : (p : Formalism.L2.G.Pend.WW p) ∣ Formalism.MainNotions.FormalGroupSystem.sigW p y - y ^ p := by
  have h0 : WittVector.constantCoeff (Formalism.MainNotions.FormalGroupSystem.sigW p y - y ^ p) = 0 := by
    rw [map_sub, map_pow]
    show (WittVector.frobenius y).coeff 0 - y.coeff 0 ^ p = 0
    rw [WittVector.coeff_frobenius_charP, sub_self]
  have hnu : ¬ IsUnit (Formalism.MainNotions.FormalGroupSystem.sigW p y - y ^ p) := fun hu => by
    have := hu.map (WittVector.constantCoeff (p := p) (R := Formalism.L2.G.Pend.kb p))
    rw [h0] at this
    exact not_isUnit_zero this
  have hm := (IsLocalRing.mem_maximalIdeal _).2 hnu
  rwa [(WittVector.irreducible p (k := Formalism.L2.G.Pend.kb p)).maximalIdeal_eq, Ideal.mem_span_singleton] at hm
