-- Prove2me | solution 1 for CVQKD.Invariant.separate_cutoffs_imply_total
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:21.521663+00:00
-- url     : https://prove2.me/submissions/634fc595-5c2f-44d3-b14b-72d8ba5b7ea8

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

theorem solution (n K : ℕ) (Ψ : PhysicalSpace n)
    (hAB : abPhotonCutoff n K Ψ = Ψ) (hcopy : copyPhotonCutoff n K Ψ = Ψ) :
    physicalPhotonCutoff n (2 * K) Ψ = Ψ := by
  apply lp.ext
  funext d
  simp only [physicalPhotonCutoff, occupationProjection_apply]
  split_ifs with hd
  · rfl
  · have hab := congrArg (fun x : PhysicalSpace n => x d) hAB
    have hc := congrArg (fun x : PhysicalSpace n => x d) hcopy
    simp only [abPhotonCutoff, occupationProjection_apply] at hab
    simp only [copyPhotonCutoff, occupationProjection_apply] at hc
    have hdeg := ab_add_copy_degree d
    by_cases ha : abPhotonDegree d ≤ K
    · have hc' : ¬copyPhotonDegree d ≤ K := by omega
      simpa only [if_neg hc'] using hc
    · simpa only [if_neg ha] using hab
