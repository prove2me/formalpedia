-- Prove2me | Theorems.hex_32.hex_91.Thm_BookProof_QuadratureEsa_ae_eq_zero_of_moments_prime
-- name    : BookProof.QuadratureEsa.ae_eq_zero_of_moments_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:38:28.493528+00:00
-- url     : https://prove2.me/theorems/32919cab-0ad8-4e64-9e81-ff63a4a1d116
-- title:
--   BookProof.QuadratureEsa.ae_eq_zero_of_moments'
-- statement:
--   BookProof.QuadratureEsa.ae_eq_zero_of_moments'

-- Generated from ChapterQuadratureEsa.lean — theorem BookProof.QuadratureEsa.ae_eq_zero_of_moments'
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_dd.hex_1e.Def_ChapterHermiteRelativeBound
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_a1.hex_4f.Def_ChapterQuadratureEsa
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
open BookProof.HermiteCore
open BookProof.HermiteProductCore
open BookProof.QuadratureEsa



open MeasureTheory MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.FarisLavine
open BookProof.NavierStokesFlow.DifferentialL2
open BookProof.HermiteRelative
open BookProof.YangMillsHermite
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

variable {d : ℕ}

theorem BookProof.QuadratureEsa.ae_eq_zero_of_moments_prime {v : Vd d → ℂ}
    (hmeas : AEStronglyMeasurable v (volume : Measure (Vd d)))
    (hexp : ∀ c : ℝ, Integrable (fun x : Vd d => Real.exp (c * ‖x‖) * ‖v x‖))
    (hmom : ∀ p : MvPolynomial (Fin d) ℂ,
      ∫ x : Vd d, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p * v x = 0) :
    ∀ᵐ x : Vd d, v x = 0 := by sorry
