-- Prove2me | solution 1 for Formalism.L2.Ker.nm_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:38:28.058773+00:00
-- url     : https://prove2.me/submissions/f140cf93-b3df-46d8-854f-29a76c1eb20a

import Mathlib
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSimpArgs false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL Formalism.BranchingDeterminantCap
variable {N n : ℕ} (hN : N = n + 1) (l : DomWeight N) (s : DomWeight n)
namespace Formalism.L2.Ker
theorem _root_.solution (W Fv JW JH x hs hl b cR : ℝ) (xpos : 0 < x) (hspos : 0 < hs) (hlpos : 0 < hl) (bpos : 0 < b)
    (cne : cR ≠ 0) (W0 : 0 ≤ W) (F0 : 0 ≤ Fv) (e2 : (W * b / (cR * (x / hl))) ^ 2 ≤ Fv * JW) (e3 : JW * hs = JH * W)
    (e4 : (cR * x / (hs * b)) * (cR * x / (hs * b)) * JH = cR * cR * x) :
    W / hs ≤ cR ^ 2 * (x / hl) * (Fv / hl) := by
  have JHv : JH = hs ^ 2 * b ^ 2 / x := by
    have h1 : (cR * x / (hs * b)) * (cR * x / (hs * b)) = cR ^ 2 * x ^ 2 / (hs ^ 2 * b ^ 2) := by field_simp
    rw [h1] at e4
    have h2 : cR ^ 2 * x ^ 2 / (hs ^ 2 * b ^ 2) ≠ 0 := by positivity
    have h3 : JH = cR * cR * x / (cR ^ 2 * x ^ 2 / (hs ^ 2 * b ^ 2)) := by
      rw [eq_div_iff h2, mul_comm]; exact e4
    rw [h3]; field_simp
  have JWv : JW = hs * b ^ 2 * W / x := by
    have : JW = JH * W / hs := by rw [← e3]; field_simp
    rw [this, JHv]; field_simp
  rcases W0.eq_or_lt with h0 | hWpos
  · rw [← h0, zero_div]; positivity
  · rw [JWv] at e2
    have e5 : W * hl ^ 2 ≤ cR ^ 2 * x * Fv * hs := by
      have e6 : (W * b / (cR * (x / hl))) ^ 2 = W ^ 2 * b ^ 2 * hl ^ 2 / (cR ^ 2 * x ^ 2) := by field_simp
      rw [e6, div_le_iff₀ (by positivity)] at e2
      have e7 : Fv * (hs * b ^ 2 * W / x) * (cR ^ 2 * x ^ 2) = (cR ^ 2 * x * Fv * hs) * (W * b ^ 2) := by field_simp
      rw [e7] at e2
      have e8 : W ^ 2 * b ^ 2 * hl ^ 2 = (W * hl ^ 2) * (W * b ^ 2) := by ring
      rw [e8] at e2
      exact le_of_mul_le_mul_right e2 (by positivity)
    rw [div_le_iff₀ hspos]
    have : cR ^ 2 * (x / hl) * (Fv / hl) * hs = (cR ^ 2 * x * Fv * hs) / hl ^ 2 := by field_simp
    rw [this, le_div_iff₀ (by positivity)]
    exact e5
end Formalism.L2.Ker
