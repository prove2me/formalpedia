-- Prove2me | Theorems.hex_1d.hex_53.Thm_BookProof_ScalaronHermiteEsa_ae_eq_zero_of_moments_of_gaussExpDecay
-- name    : BookProof.ScalaronHermiteEsa.ae_eq_zero_of_moments_of_gaussExpDecay
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:42:23.81218+00:00
-- url     : https://prove2.me/theorems/1d536edb-4c79-42bb-951a-d514f5d8b802
-- title:
--   `BookProof.ScalaronHermiteEsa.ae_eq_zero_of_moments_of_gaussExpDecay` {u : Vd d → ℂ} (hu : GaussExpDecay u) (hmom : ∀ p : MvPolynomial (Fin d) ℂ, ∫ x : Vd d, pgFun p x * u x = 0) :
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronHermiteEsa`.
--
--   `BookProof.ScalaronHermiteEsa.ae_eq_zero_of_moments_of_gaussExpDecay` {u : Vd d → ℂ} (hu : GaussExpDecay u) (hmom : ∀ p : MvPolynomial (Fin d) ℂ, ∫ x : Vd d, pgFun p x * u x = 0) : ∀ᵐ x : Vd d, u x = 0
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronHermiteEsa.ae_eq_zero_of_moments_of_gaussExpDecay`.

-- Generated from ChapterScalaronHermiteEsa.lean — theorem BookProof.ScalaronHermiteEsa.ae_eq_zero_of_moments_of_gaussExpDecay
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_f6.hex_77.Def_ChapterScalaronHermiteEsa
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteCore
open BookProof.HermiteProductCore
open BookProof.ScalaronHermiteEsa



open MeasureTheory Complex MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine BookProof.Starobinsky
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ScalaronHermiteEsa.ae_eq_zero_of_moments_of_gaussExpDecay {u : Vd d → ℂ} (hu : GaussExpDecay u)
    (hmom : ∀ p : MvPolynomial (Fin d) ℂ, ∫ x : Vd d, pgFun p x * u x = 0) :
    ∀ᵐ x : Vd d, u x = 0 := by sorry
