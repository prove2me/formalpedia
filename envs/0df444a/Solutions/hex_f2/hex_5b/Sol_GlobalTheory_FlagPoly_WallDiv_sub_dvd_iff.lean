-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.sub_dvd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:01:23.013989+00:00
-- url     : https://prove2.me/submissions/665aa6f5-fa3f-4310-8e4f-fcbedb323b52

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_02.hex_7a.Thm_GlobalTheory_FlagPoly_WallDiv_sub_dvd_sub_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {σ : Type} [DecidableEq σ]
namespace GlobalTheory.FlagPoly.WallDiv
theorem _root_.solution {a b : σ} (hab : a ≠ b) (Q : MvPolynomial σ ℝ) :
    (X a - X b : MvPolynomial σ ℝ) ∣ Q ↔ rename (Function.update id a b) Q = 0 := by
  constructor
  · rintro ⟨R, rfl⟩
    simp [hab.symm]
  · intro h
    simpa [h] using sub_dvd_sub_rename a b Q
end GlobalTheory.FlagPoly.WallDiv
