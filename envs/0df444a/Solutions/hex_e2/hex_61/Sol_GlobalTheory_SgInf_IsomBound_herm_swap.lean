-- Prove2me | solution 1 for GlobalTheory.SgInf.IsomBound.herm_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:46:51.021695+00:00
-- url     : https://prove2.me/submissions/994d9d62-b123-4a01-906b-8162f0d8b1e6

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
import Theorems.hex_f7.hex_19.Thm_GlobalTheory_SgInf_IsomBound_star_dot_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]
namespace GlobalTheory.SgInf.IsomBound
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) (v w : Fin n → ℂ) :
    herm H v w = star (herm H w v) := by
  unfold herm
  rw [star_dotProduct, star_dot_mulVec, hH]
end GlobalTheory.SgInf.IsomBound
