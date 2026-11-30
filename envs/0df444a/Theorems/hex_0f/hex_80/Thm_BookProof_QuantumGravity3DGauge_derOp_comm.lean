-- Prove2me | Theorems.hex_0f.hex_80.Thm_BookProof_QuantumGravity3DGauge_derOp_comm
-- name    : BookProof.QuantumGravity3DGauge.derOp_comm
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T05:02:26.997386+00:00
-- url     : https://prove2.me/theorems/0f80cfeb-82fd-4b67-ba1e-b5586aa004d3
-- title:
--   The Lean 4 theorem `derOp_comm` in the `ChapterQuantumGravity3DGauge` chapter of the timepiece formalization
-- statement:
--   Formal statement of `BookProof.QuantumGravity3DGauge.derOp_comm` from the timepiece Lean 4 formalization.
-- source:
--   https://github.com/leonardopedro/timepiece

-- Generated from ChapterQuantumGravity3DGauge.lean — theorem BookProof.QuantumGravity3DGauge.derOp_comm
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Mathlib
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsHermite
open BookProof.QuantumGravity3DGauge



open MeasureTheory Complex MvPolynomial Filter Topology
open BookProof.HermiteProductCore BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.HermiteGalerkin
open BookProof.HashimotoShiftInvert BookProof.QuantumGravityDensitized

noncomputable section

variable {d : ℕ}

theorem BookProof.QuantumGravity3DGauge.derOp_comm (j k : Fin d) (p : MvPolynomial (Fin d) ℂ) :
    derOp j (derOp k p) = derOp k (derOp j p) := by sorry
