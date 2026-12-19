-- Prove2me | solution 1 for CVQKD.Fock.unnormalizedCoherent_degree
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:52.635504+00:00
-- url     : https://prove2.me/submissions/443c8d5f-3482-4f67-a949-b208aa8e49f5

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail

noncomputable section

/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/
open scoped BigOperators ComplexOrder Topology
open Matrix Filter
open CVQKD
open CVQKD.Fock
open CVQKD.FockKernelSeries

theorem solution (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) (k : ℕ) :
    occupationProjection (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k)
      (unnormalizedCoherent n A) = coherentSector n k A := by
  classical
  rw [unnormalizedCoherent, ContinuousLinearMap.map_tsum _
    (summable_coherentSector n hn A hA)]
  have hterm (j : ℕ) : occupationProjection
      (fun d : Occupation (PhysicalModes n) => d.degree = 2 * k) (coherentSector n j A) =
        if j = k then coherentSector n k A else 0 := by
    apply lp.ext
    funext d
    by_cases hj : j = k
    · subst j
      simp only [occupationProjection_apply, if_true]
      by_cases hd : d.degree = 2 * k
      · simp [hd]
      · have hz : coherentSector n k A d = 0 := by
          by_contra hz
          exact hd (coherentSector_support_degree n k A d hz)
        simp [hd, hz]
    · simp only [occupationProjection_apply, if_neg hj, lp.coeFn_zero, Pi.zero_apply]
      by_cases hd : d.degree = 2 * k
      · have hz : coherentSector n j A d = 0 := by
          by_contra hz
          have hs := coherentSector_support_degree n j A d hz
          omega
        simp [hd, hz]
      · simp [hd]
  simp_rw [hterm]
  exact tsum_ite_eq k (fun _ => coherentSector n k A)
