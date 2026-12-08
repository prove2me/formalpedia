-- Prove2me | solution 3 for BookProof.BookBrstYangMills.AfieldPoly_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:11:27.083481+00:00
-- url     : https://prove2.me/submissions/adede6a1-cc29-46bf-85fb-1185a80822ea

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold AfieldPoly; first | rfl | simp_all | ring | omega | grind | aesop)
