-- Prove2me | Theorems.hex_3e.hex_d1.Thm_DensityPurification_traceLeft_pureDensity
-- name    : DensityPurification.traceLeft_pureDensity
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T01:18:31.87887+00:00
-- url     : https://prove2.me/theorems/3ed12e82-d1b6-501b-8c1f-26291d29c1f0
-- title:
--   The canonical purification has the right marginal
-- statement:
--   The canonical purification of a positive semidefinite operator has that operator as its marginal:
--   tracing out the reference (first) register of $|\psi_\rho\rangle\langle\psi_\rho|$, where
--   $\psi_\rho$ is the vectorization of $\sqrt{\rho}$, returns $\rho$:
--   $$ \mathrm{Tr}_{R}\,\bigl[\,|\psi_\rho\rangle\langle\psi_\rho|\,\bigr] = \rho . $$
--   No normalisation of $\rho$ is assumed; positive semidefiniteness alone suffices.
-- source:
--   Derived statements, proved here, about the canonical purification `densityPurification` of Def_QAlgorithms_Papers_Independent_Information100_P22: its marginal and its normalisation. Submitted because the definition was on the platform with its defining property unproved, so nothing could be cited about it.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_7d.hex_6a.Def_QAlgorithms_Papers_Independent_Information100_P22

open QAlgorithms

open QAlgorithms.Papers.Independent.Information100.P22 (densityPurification)

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder

noncomputable section

namespace DensityPurification

theorem traceLeft_pureDensity {I : Type} [Fintype I] [DecidableEq I]
    (rho : Matrix I I ℂ) (h : rho.PosSemidef) :
    traceLeft (pureDensity (densityPurification rho)) = rho := by
  sorry

end DensityPurification
