-- Prove2me | Theorems.hex_42.hex_4a.Thm_BookProof_ScalaronHermiteEsa_gaussExpDecay_potential_sub
-- name    : BookProof.ScalaronHermiteEsa.gaussExpDecay_potential_sub
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T11:42:19.979977+00:00
-- url     : https://prove2.me/theorems/424a6258-472c-4c0d-b868-78a13b3c4f86
-- title:
--   `BookProof.ScalaronHermiteEsa.gaussExpDecay_potential_sub` {W : Vd d → ℝ} (hWc : Continuous W) (hWb : ExpBounded W) (z : ℂ) (w : L2d d) : GaussExpDecay (fun x : Vd d => (((W x : ℝ)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterScalaronHermiteEsa`.
--
--   `BookProof.ScalaronHermiteEsa.gaussExpDecay_potential_sub` {W : Vd d → ℝ} (hWc : Continuous W) (hWb : ExpBounded W) (z : ℂ) (w : L2d d) : GaussExpDecay (fun x : Vd d => (((W x : ℝ) : ℂ) - z) * (w : Vd d → ℂ) x)
--
--   Formalization note: Lean 4 identifier `BookProof.ScalaronHermiteEsa.gaussExpDecay_potential_sub`.

-- Generated from ChapterScalaronHermiteEsa.lean — theorem BookProof.ScalaronHermiteEsa.gaussExpDecay_potential_sub
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_f6.hex_77.Def_ChapterScalaronHermiteEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
open BookProof.HermiteProductCore
open BookProof.QgHermiteCore
open BookProof.ScalaronHermiteEsa



open MeasureTheory Complex MvPolynomial FourierTransform
open BookProof.HermiteProductCore BookProof.QgHermiteCore BookProof.QgHermiteFriedrichs
open BookProof.QgHermiteOscillator BookProof.FarisLavine BookProof.Starobinsky
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {d : ℕ}

theorem BookProof.ScalaronHermiteEsa.gaussExpDecay_potential_sub {W : Vd d → ℝ} (hWc : Continuous W) (hWb : ExpBounded W)
    (z : ℂ) (w : L2d d) :
    GaussExpDecay (fun x : Vd d => (((W x : ℝ) : ℂ) - z) * (w : Vd d → ℂ) x) := by sorry
