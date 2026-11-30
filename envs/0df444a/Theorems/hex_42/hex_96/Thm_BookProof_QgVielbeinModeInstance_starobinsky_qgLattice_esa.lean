-- Prove2me | Theorems.hex_42.hex_96.Thm_BookProof_QgVielbeinModeInstance_starobinsky_qgLattice_esa
-- name    : BookProof.QgVielbeinModeInstance.starobinsky_qgLattice_esa
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:38:26.700058+00:00
-- url     : https://prove2.me/theorems/429615be-ecbd-4685-88eb-7dc73cbe3952
-- title:
--   `BookProof.QgVielbeinModeInstance.starobinsky_qgLattice_esa` (M alpha : ℝ) (halpha : 0 < alpha) (sig : VMode L → ℝ) (hsig : ∀ a, 1 ≤ sig a) (g : ℝ) : EssentiallySelfAdjointOn (secN
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgVielbeinModeInstance`.
--
--   `BookProof.QgVielbeinModeInstance.starobinsky_qgLattice_esa` (M alpha : ℝ) (halpha : 0 < alpha) (sig : VMode L → ℝ) (hsig : ∀ a, 1 ≤ sig a) (g : ℝ) : EssentiallySelfAdjointOn (secN (starobinskyWall M alpha halpha) (qgLatticeModes L sig hsig g)).dom (secData (starobinskyWall M alpha halpha) (qgLatticeModes L sig hsig g)).ext
--
--   Formalization note: Lean 4 identifier `BookProof.QgVielbeinModeInstance.starobinsky_qgLattice_esa`.

-- Generated from ChapterQgVielbeinModeInstance.lean — theorem BookProof.QgVielbeinModeInstance.starobinsky_qgLattice_esa
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Mathlib
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
open BookProof.QgOuterFockCoreFL
open BookProof.QgOuterFockCoreFL.CoreData
open BookProof.QgVielbeinModeInstance



open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

variable {ι : Type*}

variable [Fintype ι] [DecidableEq ι]
variable (L : ℕ) [NeZero L]

theorem BookProof.QgVielbeinModeInstance.starobinsky_qgLattice_esa (M alpha : ℝ) (halpha : 0 < alpha) (sig : VMode L → ℝ)
    (hsig : ∀ a, 1 ≤ sig a) (g : ℝ) :
    EssentiallySelfAdjointOn
        (secN (starobinskyWall M alpha halpha) (qgLatticeModes L sig hsig g)).dom
      (secData (starobinskyWall M alpha halpha) (qgLatticeModes L sig hsig g)).ext := by sorry
