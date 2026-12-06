-- Prove2me | solution 2 for GlobalTheory.IsoCompl.exists_right_inv_of_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:47:45.617417+00:00
-- url     : https://prove2.me/submissions/88c9d842-871f-469f-b187-e7195ae70af6

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_b3.hex_c4.Thm_GlobalTheory_IsoCompl_exists_right_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
variable {E : Type} [Field E]
namespace GlobalTheory.IsoCompl
theorem _root_.solution {b v : ℕ} (Q : Matrix (Fin b) (Fin v) E) (h : Q.rank = b) :
    ∃ L : Matrix (Fin v) (Fin b) E, Q * L = 1 := by
  refine exists_right_inv Q ?_
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank, h, Module.finrank_fin_fun]
end GlobalTheory.IsoCompl
