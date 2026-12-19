-- Prove2me | solution 1 for CVQKD.Fock.normalizedCoherent_phase_series
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:25.851955+00:00
-- url     : https://prove2.me/submissions/9aa5a57e-8c29-49fb-ba75-68f073c05d7c

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Theorems.hex_77.hex_92.Thm_CVQKD_Fock_phase_self_mul_conjTranspose

noncomputable section

section
/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/

open scoped BigOperators ComplexOrder Topology
open Matrix Filter
namespace CVQKD.Fock
open FockKernelSeries

private theorem phase_mem_domain (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1)
    (hA : (1 - A * A.conjTranspose).PosDef) :
    (1 - (z • A) * (z • A).conjTranspose).PosDef := by
  rwa [phase_self_mul_conjTranspose A z hz]

private theorem normalizingDeterminant_phase (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) :
    normalizingDeterminant (z • A) = normalizingDeterminant A := by
  have h := det_one_sub_self_mul_conjTranspose (z • A)
  rw [phase_self_mul_conjTranspose A z hz, det_one_sub_self_mul_conjTranspose A] at h
  exact Complex.ofReal_injective h.symm

private theorem coherentPrefactor_phase (n : ℕ) (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) :
    coherentPrefactor n (z • A) = coherentPrefactor n A := by
  simp only [coherentPrefactor, normalizingDeterminant_phase A z hz]
end CVQKD.Fock
end

/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/
open scoped BigOperators ComplexOrder Topology
open Matrix Filter
open CVQKD
open CVQKD.Fock
open CVQKD.FockKernelSeries

theorem solution (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) (z : ℂ) (hz : ‖z‖ = 1) :
    HasSum (fun k => z ^ k • (coherentPrefactor n A • coherentSector n k A))
      (normalizedCoherent n (z • A)) := by
  have h := (summable_coherentSector n hn (z • A)
    (phase_mem_domain A z hz hA)).hasSum.const_smul (coherentPrefactor n A)
  change HasSum (fun k => coherentPrefactor n A • coherentSector n k (z • A))
    (coherentPrefactor n A • unnormalizedCoherent n (z • A)) at h
  have ht : coherentPrefactor n A • unnormalizedCoherent n (z • A) =
      normalizedCoherent n (z • A) := by
    rw [normalizedCoherent, coherentPrefactor_phase n A z hz]
  rw [ht] at h
  convert h using 1
  funext k
  rw [coherentSector_phase]
  exact (smul_comm (coherentPrefactor n A) (z ^ k) (coherentSector n k A)).symm
