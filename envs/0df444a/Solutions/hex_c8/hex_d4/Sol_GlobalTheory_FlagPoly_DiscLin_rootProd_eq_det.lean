-- Prove2me | solution 1 for GlobalTheory.FlagPoly.DiscLin.rootProd_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:46:22.624986+00:00
-- url     : https://prove2.me/submissions/a4fe57cf-3f01-4eeb-921f-5a9a9fdaa863

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.DiscLin
namespace GlobalTheory.FlagPoly.DiscLin
theorem _root_.solution {R : Type*} [CommRing R] {N : ℕ} (v : Fin N → R) :
    (∏ a : Fin N, ∏ b : Fin N, if a < b then v a - v b else 1) =
      (Matrix.vandermonde (fun i => -v i)).det := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_filter]
  refine Finset.prod_congr (by ext b; simp) fun b _ => by ring
end GlobalTheory.FlagPoly.DiscLin
