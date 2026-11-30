-- Prove2me | solution 1 for GlobalTheory.LocGL.SupportRing.Pos.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:28:15.091801+00:00
-- url     : https://prove2.me/submissions/2072dc0e-483f-4ebc-9615-55ed44550bdd

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_2e.hex_c1.Thm_GlobalTheory_LocGL_SupportRing_Pos_zsmul
import Theorems.hex_c1.hex_da.Thm_GlobalTheory_LocGL_SupportRing_pos_sum
import Theorems.hex_5a.hex_de.Thm_GlobalTheory_LocGL_SupportRing_eq_sum_bas
import Theorems.hex_a5.hex_55.Thm_GlobalTheory_LocGL_SupportRing_pos_bas_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.SupportRing
open GlobalTheory.SmGL.MultiIrr GlobalTheory.JHMult
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {A : Type 1} [CommRing A]
variable {Ψ : GrothGL k ≃+ A}
namespace GlobalTheory.LocGL.SupportRing
namespace Pos
theorem _root_.solution (hΨ : IsProductIso k Ψ) {a b : A} (ha : Pos Ψ a) (hb : Pos Ψ b) : Pos Ψ (a * b) := by
  rw [eq_sum_bas (Ψ := Ψ) a, eq_sum_bas (Ψ := Ψ) b, Finset.sum_mul_sum]
  refine pos_sum _ fun x _ => pos_sum _ fun y _ => ?_
  rw [smul_mul_smul_comm]
  exact (pos_bas_mul hΨ x y).zsmul (mul_nonneg (ha x) (hb y))
end Pos
end GlobalTheory.LocGL.SupportRing
