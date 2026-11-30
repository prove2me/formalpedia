-- Prove2me | Theorems.hex_29.hex_2c.Thm_MarkovScattering_ParticleSpecies_compression_square_gap
-- name    : MarkovScattering.ParticleSpecies.compression_square_gap
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:20:54.526327+00:00
-- url     : https://prove2.me/theorems/292cccb4-afce-5aa2-b7f4-eb4b888f0a81
-- title:
--   Two-insertion measurements quantify loss from a measured subspace
-- statement:
--   Let $E$ isometrically embed a finite measured space and let $T$ be Hermitian. The compression of $T^2$ minus the square of its compression equals the Gram matrix of $(I-EE^*)TE$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleSpeciesSameMode.lean#L31-L56

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
open Matrix
open scoped Matrix ComplexOrder

variable {X V : Type*} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]

theorem MarkovScattering.ParticleSpecies.compression_square_gap (E : Matrix X V ℂ) (T : Matrix X X ℂ)
    (hE : Eᴴ * E = 1) (hT : T.IsHermitian) :
    let leakage := (1 - E * Eᴴ) * T * E
    Eᴴ * (T * T) * E - (Eᴴ * T * E) * (Eᴴ * T * E) = leakageᴴ * leakage := by sorry
