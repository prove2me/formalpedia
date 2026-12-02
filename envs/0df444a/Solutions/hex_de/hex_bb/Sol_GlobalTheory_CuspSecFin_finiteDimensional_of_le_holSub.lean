-- Prove2me | solution 1 for GlobalTheory.CuspSecFin.finiteDimensional_of_le_holSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:07:53.063158+00:00
-- url     : https://prove2.me/submissions/a2f756a4-8437-4e80-b294-8dc2a102ac15

import Mathlib
import Definitions.hex_88.hex_fa.Def_Formalism_LocalToGlobal_ProjectiveLattices_JFDFree
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_75.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFirstMinimumLowerBoundNearMax
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MahlerCompactness
import Definitions.hex_34.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteDimensionalOfLeHolSub
import Theorems.hex_15.hex_67.Thm_GlobalTheory_CuspSecFin_mem_SS_of_mem_holSub
import Theorems.hex_f0.hex_1b.Thm_GlobalTheory_CuspSecFin_exists_finset_vanishing
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.PjFree
open GlobalTheory GlobalTheory.CuspSecFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.CuspSecFin
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (Comp : Type) [Fintype Comp] (X : Comp → Data E r) (la : ∀ k, Wt (X k).Ψ r), (∀ k, ∃ Y : DataX E r, Y.toData = X k) → ∀ W : Submodule ℂ (FDSec X), W ≤ holSub X la → (∀ P ∈ W, ∀ k, ∀ x ∉ (X k).dom, P k x = 0) → FiniteDimensional ℂ W := by
  intro E _ _ _ r Comp _ X la hX W hW hoff
  choose N hN using fun k => exists_finset_vanishing (X k) (la k) (hX k)
  let ev : W →ₗ[ℂ] ((Σ k, N k) → ℂ) :=
    { toFun := fun P p => P.1 p.1 p.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective ev ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨P, hP⟩ h0
  refine Subtype.ext (funext fun k => funext fun x => ?_)
  by_cases hx : x ∈ (X k).dom
  · exact hN k (P k) (mem_SS_of_mem_holSub X la (hW hP) k)
      (fun y hy => congrFun h0 ⟨k, y, hy⟩) x hx
  · exact hoff P hP k x hx
end GlobalTheory.CuspSecFin
