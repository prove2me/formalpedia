-- Prove2me | solution 1 for GlobalTheory.ModelData.Scalar.tx_nest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:14:58.740229+00:00
-- url     : https://prove2.me/submissions/b5b19825-7bcf-4d44-8ac3-96432d05f85f

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_59.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationSeriesTermsNestStatement
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsSeriesScalarIndependentOfLeve
import Theorems.hex_f6.hex_8b.Thm_GlobalTheory_ModelData_Scalar_tx_congr
import Theorems.hex_67.hex_c5.Thm_GlobalTheory_ModelData_Scalar_lab_nsmul
import Theorems.hex_7a.hex_15.Thm_GlobalTheory_ModelData_Scalar_lab_tower
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_75.hex_22.Thm_GlobalTheory_T_degenerationSeriesTerms_nest
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.ModelData GlobalTheory.ModelData.Scalar
variable {O : Type} [CommRing O] {N : NumD O} {La : Type} [AddCommGroup La] {EF : LinearMap.BilinForm ℤ La}
  {ζ : ℕ → Oˣ} {lab : ∀ k : ℕ, La → N.QT k}
namespace GlobalTheory.ModelData.Scalar
theorem _root_.solution [TopologicalSpace O] (h : Labels N EF ζ lab) {n m M : ℕ} (hn : Odd n) (hm : Odd m) (hM : M = n * m)
    (x : La) : N.tx M (lab _ (n • x)) = N.tx m (lab _ x) := by
  subst hM
  have hK : (n * m) ^ 2 = m ^ 2 * n ^ 2 := by ring
  let P := lab ((n * m) ^ 2) x
  let p : N.QT (m ^ 2) := ⟨(P.1.1, P.1.2 ^ n ^ 2), by
    rw [NumD.mem_QT, ← pow_mul, mul_comm (n ^ 2), ← hK]
    exact N.mem_QT.1 P.2⟩
  have e1 := lab_nsmul h (pow_pos (hn.mul hm).pos 2) x n
  have e2 := lab_tower h (pow_pos hm.pos 2) (pow_pos hn.pos 2) hK x p rfl rfl
  rw [← tx_congr N (hn.mul hm) e1, ← tx_congr N hm e2, NumD.tx, NumD.tx]
  refine tsum_congr fun χ => GlobalTheory.T.degenerationSeriesTerms_nest O N n m hn hm _ p rfl ?_ χ
  change P.1.2 ^ n ^ 2 = (P.1.2 ^ n) ^ n
  rw [← pow_mul, sq n]
end GlobalTheory.ModelData.Scalar
