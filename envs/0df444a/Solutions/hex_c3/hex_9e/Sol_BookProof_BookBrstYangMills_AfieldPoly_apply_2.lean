-- Prove2me | solution 2 for BookProof.BookBrstYangMills.AfieldPoly_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:45:33.204504+00:00
-- url     : https://prove2.me/submissions/a9490df0-c834-4728-9c4a-4954a89a6dfe

-- Generated from ChapterBookBrstYangMills.lean — theorem BookProof.BookBrstYangMills.AfieldPoly_apply
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Mathlib
import Definitions.hex_2d.hex_ad.Def_ChapterBookBrstYangMills
open BookProof.BookBrstYangMills



open MvPolynomial BookProof.BRSTNilpotent BookProof.QuantumGravityBrstCharge

noncomputable section

variable {N : ℕ} (G : GaugeAlgebra N)
theorem solution (μ : Fin 4) (a : Fin N) (p : FieldPoly N) :
    AfieldPoly μ a p = X (μ, a) * p := by 
  rfl
