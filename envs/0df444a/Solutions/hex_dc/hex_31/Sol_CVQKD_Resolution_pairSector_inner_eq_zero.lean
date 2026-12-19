-- Prove2me | solution 1 for CVQKD.Resolution.pairSector_inner_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:44.890087+00:00
-- url     : https://prove2.me/submissions/34856bb1-b023-4625-a6c1-cfaed6018632

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_5a.hex_84.Thm_CVQKD_Resolution_pairSector_le_physicalDegree

noncomputable section

open scoped BigOperators ComplexOrder
open MvPolynomial
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution {n k l : ℕ} (hkl : k ≠ l)
    (u v : PhysicalSpace n) (hu : u ∈ pairSector n k) (hv : v ∈ pairSector n l) :
    inner ℂ u v = 0 := by
  have h2 : 2 * k ≠ 2 * l := by omega
  exact occupationDegreeSubspace_orthogonal
    (fun d : Occupation (PhysicalModes n) => d.degree) h2
    ⟨u, pairSector_le_physicalDegree n k hu⟩ ⟨v, pairSector_le_physicalDegree n l hv⟩
