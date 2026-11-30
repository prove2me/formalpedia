-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.Model.degFl_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:40.859492+00:00
-- url     : https://prove2.me/submissions/417e38d6-b202-404e-9627-c8f7236df068

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Theorems.hex_80.hex_da.Thm_Formalism_DegreeFormula_degreePoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Model
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.Model
theorem _root_.solution : degFl (∏ x : Ψ × Fin N, (-X x : RP Ψ N) ^ (N - 1 - (x.2 : ℕ))) = 1 :=
  Formalism.DegreeFormula.degreePoint Ψ N
end GlobalTheory.CompanionTheory.Ar.Top.Model
