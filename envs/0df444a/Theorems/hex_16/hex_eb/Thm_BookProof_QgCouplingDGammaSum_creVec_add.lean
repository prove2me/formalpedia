-- Prove2me | Theorems.hex_16.hex_eb.Thm_BookProof_QgCouplingDGammaSum_creVec_add
-- name    : BookProof.QgCouplingDGammaSum.creVec_add
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:16:40.261977+00:00
-- url     : https://prove2.me/theorems/16ebda68-e9dd-48e8-b4c2-bcb77b450692
-- title:
--   `BookProof.QgCouplingDGammaSum.creVec_add` (v w : ℕ →₀ ℂ) (x : FockAlg) : creVec (v + w) x = creVec v x + creVec w x
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.creVec_add` (v w : ℕ →₀ ℂ) (x : FockAlg) : creVec (v + w) x = creVec v x + creVec w x
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.creVec_add`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.creVec_add
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

theorem BookProof.QgCouplingDGammaSum.creVec_add (v w : ℕ →₀ ℂ) (x : FockAlg) :
    creVec (v + w) x = creVec v x + creVec w x := by sorry
