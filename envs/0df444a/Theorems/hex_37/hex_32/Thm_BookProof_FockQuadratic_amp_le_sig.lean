-- Prove2me | Theorems.hex_37.hex_32.Thm_BookProof_FockQuadratic_amp_le_sig
-- name    : BookProof.FockQuadratic.amp_le_sig
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T20:57:34.494231+00:00
-- url     : https://prove2.me/theorems/3732b409-0013-4043-b10a-558b5bed6dcf
-- title:
--   `BookProof.FockQuadratic.amp_le_sig` {ω : ι → ℝ} (hω : ∀ i, 0 ≤ ω i) {P Q a : Idx ι} (hPQ : deg P + deg Q ≤ 2) : amp P Q a ≤ 2 * sig ω a
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockQuadraticEsa`.
--
--   `BookProof.FockQuadratic.amp_le_sig` {ω : ι → ℝ} (hω : ∀ i, 0 ≤ ω i) {P Q a : Idx ι} (hPQ : deg P + deg Q ≤ 2) : amp P Q a ≤ 2 * sig ω a
--
--   Formalization note: Lean 4 identifier `BookProof.FockQuadratic.amp_le_sig`.

-- Generated from ChapterFockQuadraticEsa.lean — theorem BookProof.FockQuadratic.amp_le_sig
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_54.hex_cf.Def_ChapterOperatorSeriesEsa
import Mathlib
import Definitions.hex_6f.hex_3b.Def_ChapterFockQuadraticEsa
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
open BookProof.ChapterA3n
open BookProof.NavierStokesFlow.HermiteFarisLavine
open BookProof.FockQuadratic

variable {ι : Type*}


open scoped ENNReal


open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.LpNat BookProof.OperatorSeries

noncomputable section

theorem BookProof.FockQuadratic.amp_le_sig {ω : ι → ℝ} (hω : ∀ i, 0 ≤ ω i) {P Q a : Idx ι} (hPQ : deg P + deg Q ≤ 2) :
    amp P Q a ≤ 2 * sig ω a := by sorry
