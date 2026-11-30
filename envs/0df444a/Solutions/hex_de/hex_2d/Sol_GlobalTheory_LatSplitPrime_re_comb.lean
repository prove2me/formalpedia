-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.re_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:32:37.773078+00:00
-- url     : https://prove2.me/submissions/80c81a9a-2779-4c2a-b2ba-3dbe716be934

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
import Theorems.hex_47.hex_f9.Thm_GlobalTheory_LatSplitPrime_sum_orth
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
omit [NumberField E] [IsCMField E]
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) {Q : Matrix (Fin r) (Fin r) ℂ} {p : ℕ}
    (hQ : FD.gram τ G Q = Matrix.diagonal fun a : Fin r => ((FD.sgn p (a : ℕ) : ℝ) : ℂ)) (c : Fin r → ℂ) :
    (FD.hermC τ G (Q *ᵥ c) (Q *ᵥ c)).re = ∑ a, Complex.normSq (c a) * FD.sgn p (a : ℕ) := by
  have h1 : ∀ a b, sesqC τ G (FD.col Q a) (FD.col Q b) =
      Matrix.diagonal (fun a : Fin r => ((FD.sgn p (a : ℕ) : ℝ) : ℂ)) a b := fun a b => congrFun (congrFun hQ a) b
  have h2 : Q *ᵥ c = ∑ a, c a • FD.col Q a := by
    ext k
    simp [Matrix.mulVec, dotProduct, FD.col, mul_comm]
  have h3 := sum_orth (sesqC τ G) c (FD.col Q) fun a b hab => by rw [h1, Matrix.diagonal_apply_ne _ hab]
  rw [← h2] at h3
  refine (congrArg Complex.re h3).trans ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h1, Matrix.diagonal_apply_eq, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
end GlobalTheory.LatSplitPrime
