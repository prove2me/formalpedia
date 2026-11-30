-- Prove2me | solution 1 for GlobalTheory.DualWeyl.EvBound.sum_sq_norm_evalAt_onBasis_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:56:19.906228+00:00
-- url     : https://prove2.me/submissions/4108297e-e429-4a3f-b518-746669c75ae6

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylExtremalReproducingNormSqOne
import Definitions.hex_7c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylOrthonormalBasisValuesAtUnitarySumSqLeOn
import Theorems.hex_7c.hex_d4.Thm_GlobalTheory_DualWeyl_Repro_exists_repr
import Theorems.hex_d5.hex_22.Thm_GlobalTheory_DualWeyl_Repro_form_rhoU_repr
import Theorems.hex_70.hex_46.Thm_GlobalTheory_DualWeyl_Repro_normSq_repr
import Theorems.hex_59.hex_52.Thm_GlobalTheory_DualWeyl_inner_toSpace
import Theorems.hex_e4.hex_d5.Thm_GlobalTheory_DualWeyl_normSq_rhoU
import Theorems.hex_0a.hex_0a.Thm_GlobalTheory_DualWeyl_norm_toSpace_sq
import Theorems.hex_43.hex_6a.Thm_GlobalTheory_DualWeyl_transpose_mem_unitaryGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.DualWeyl GlobalTheory.DualWeyl.EvBound
namespace GlobalTheory.DualWeyl.EvBound
theorem _root_.solution (n : ℕ) (la : Fin n → ℕ) (hla : Antitone la) (g : UN n) :
    ∑ i, ‖evalAt g.1 (((toSpace la).symm (onBasis la i) : nabla la ℂ) : Pol n ℂ)‖ ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := GlobalTheory.DualWeyl.Repro.exists_repr la
  have h1 := GlobalTheory.DualWeyl.Repro.normSq_repr hla hk
  let e : Idx la → nabla la ℂ := fun i => (toSpace la).symm (onBasis la i)
  have he : ∀ i, toSpace la (e i) = onBasis la i := fun i => (toSpace la).apply_symm_apply _
  let u : UN n := ⟨g.1ᵀ, transpose_mem_unitaryGroup g.2⟩
  rw [← h1, ← normSq_rhoU u⁻¹, ← norm_toSpace_sq, ← (onBasis la).sum_sq_norm_inner_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← he, inner_toSpace, GlobalTheory.DualWeyl.Repro.form_rhoU_repr hk]
  rfl
end GlobalTheory.DualWeyl.EvBound
