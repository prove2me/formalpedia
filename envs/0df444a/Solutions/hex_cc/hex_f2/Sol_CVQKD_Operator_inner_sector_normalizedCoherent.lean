-- Prove2me | solution 1 for CVQKD.Operator.inner_sector_normalizedCoherent
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:18.439931+00:00
-- url     : https://prove2.me/submissions/c9f3e883-0305-4397-ac14-b3c3bc432a4c

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_8f.hex_c4.Thm_CVQKD_Resolution_pairSectorProjection_normalizedCoherent

noncomputable section

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) (hn : 0 < n) (k : ℕ)
    (u : PhysicalSpace n) (hu : u ∈ pairSector n k)
    (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    inner ℂ u (normalizedCoherent n A) = inner ℂ u (normalizedSector n k A) := by
  have h := (pairSector n k).inner_starProjection_left_eq_right u (normalizedCoherent n A)
  rw [(pairSector n k).starProjection_eq_self_iff.mpr hu] at h
  exact h.trans (congrArg (inner ℂ u) (pairSectorProjection_normalizedCoherent n hn A hA k))
