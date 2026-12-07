-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.hilbertClassFieldArtinEquiv_apply_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:22:30.681265+00:00
-- url     : https://prove2.me/submissions/0ee1da4e-5ffe-41a5-bc53-5583a4ab126f

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Theorems.hex_b8.hex_a8.Thm_GroundTheory_Global_Elliptic_exists_models_isogenous
import Theorems.hex_5d.hex_d6.Thm_GroundTheory_Global_Elliptic_galClassOf_apply_j
import Theorems.hex_f9.hex_c3.Thm_GroundTheory_Global_Elliptic_galClassOf_eq_artin
import Theorems.hex_6a.hex_68.Thm_GroundTheory_Global_Elliptic_galRestrict_apply
import Theorems.hex_23.hex_a8.Thm_GroundTheory_Global_Elliptic_galRestrict_surjective
import Theorems.hex_bf.hex_f3.Thm_GroundTheory_LocalField_Abstract_galRestrict_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (a : ClassGroup (𝓞 K)) (y : ELL K) :
    ((hilbertClassFieldArtinEquiv K ℂ a ⟨ELL.j y, j_mem_hilbertClassField hK y⟩ :
        hilbertClassField K ℂ) : ℂ) =
      ELL.j ((ellMulAction (algebraMap K ℂ) hK).smul a y) := by
  classical
  obtain ⟨L, hHL, hLfin, hLgal, hL, E, hEl, hE, hiso⟩ :=
    exists_models_isogenous hK (hilbertClassField K ℂ)
  obtain ⟨τ, hτ⟩ := galRestrict_surjective hHL (hilbertClassFieldArtinEquiv K ℂ a)
  have hcls : galClassOf hK L hL τ = a := by
    rw [galClassOf_eq_artin hK L hHL hL E hE hiso, hτ, MulEquiv.symm_apply_apply]
  rw [← hτ, galRestrict_apply, ← hcls, ← galClassOf_apply_j hK L hL τ y]
  rfl
end GroundTheory.Global.Elliptic
