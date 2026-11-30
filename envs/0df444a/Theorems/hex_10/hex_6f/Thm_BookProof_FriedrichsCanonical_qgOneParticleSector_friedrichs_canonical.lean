-- Prove2me | Theorems.hex_10.hex_6f.Thm_BookProof_FriedrichsCanonical_qgOneParticleSector_friedrichs_canonical
-- name    : BookProof.FriedrichsCanonical.qgOneParticleSector_friedrichs_canonical
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-17T00:39:33.23463+00:00
-- url     : https://prove2.me/theorems/106fe7ae-63b2-4063-9f37-53290c74e1b4
-- title:
--   `BookProof.FriedrichsCanonical.qgOneParticleSector_friedrichs_canonical` (M alpha : ℝ) (hM : 0 < M) (halpha : 0 < alpha) (V3 : Polynomial ℝ) (c : ℝ) (hV3 : ∀ t : ℝ, -c ≤ V3.eval t)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFriedrichsCanonical`.
--
--   `BookProof.FriedrichsCanonical.qgOneParticleSector_friedrichs_canonical` (M alpha : ℝ) (hM : 0 < M) (halpha : 0 < alpha) (V3 : Polynomial ℝ) (c : ℝ) (hV3 : ∀ t : ℝ, -c ≤ V3.eval t) : IsSemiboundedSelfAdjointExtension c (hamCore (scalaronSectorPotential M alpha V3) (continuous_scalaronSectorPotential M alpha V3) (expBounded_scalaronSectorPotential M alpha hM V3)) (qgSectorFriedrichsOp M alpha hM halpha V3 c hV3)
--
--   Formalization note: Lean 4 identifier `BookProof.FriedrichsCanonical.qgOneParticleSector_friedrichs_canonical`.

-- Generated from ChapterFriedrichsCanonical.lean — theorem BookProof.FriedrichsCanonical.qgOneParticleSector_friedrichs_canonical
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_cc.hex_28.Def_ChapterQgHermiteCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
open BookProof.FriedrichsExtension
open BookProof.FriedrichsExtension.FormDom
open BookProof.HermiteProductCore
open BookProof.QgHermiteCore
open BookProof.QgHermiteFriedrichs
open BookProof.FriedrichsCanonical



open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable {D : Submodule ℂ F}

theorem BookProof.FriedrichsCanonical.qgOneParticleSector_friedrichs_canonical (M alpha : ℝ) (hM : 0 < M) (halpha : 0 < alpha)
    (V3 : Polynomial ℝ) (c : ℝ) (hV3 : ∀ t : ℝ, -c ≤ V3.eval t) :
    IsSemiboundedSelfAdjointExtension c
      (hamCore (scalaronSectorPotential M alpha V3)
        (continuous_scalaronSectorPotential M alpha V3)
        (expBounded_scalaronSectorPotential M alpha hM V3))
      (qgSectorFriedrichsOp M alpha hM halpha V3 c hV3) := by sorry
