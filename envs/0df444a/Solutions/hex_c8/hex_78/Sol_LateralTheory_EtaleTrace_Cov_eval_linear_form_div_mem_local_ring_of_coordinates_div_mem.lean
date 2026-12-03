-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.eval_linear_form_div_mem_local_ring_of_coordinates_div_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:59:05.753161+00:00
-- url     : https://prove2.me/submissions/9c6fc519-a58e-400d-93e5-47652ee375c9

import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
import Definitions.hex_04.hex_62.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfAll
import Theorems.hex_e8.hex_db.Thm_P2M_LateralTheory_EtaleTrace_Cov_eval__scale_one_0b399a1c1440
import Theorems.hex_c9.hex_b8.Thm_P2M_LateralTheory_EtaleTrace_Cov_eval__mem_subring_bdcf974b1258
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_ae.hex_7f.Thm_LateralTheory_EtaleTrace_Cov_kHom_mem_loc
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) (x : X) {n : ℕ}
    (u : Fin n → X.functionField) (t : X.functionField) (hu : ∀ j, u j / t ∈ loc X x)
    (g : MvPolynomial (Fin n) k) (hg : g.IsHomogeneous 1) : eval₂ (kHom p) u g / t ∈ loc X x := by
  rw [div_eq_mul_inv, ← eval₂_scale_one _ _ _ _ hg]
  exact eval₂_mem_subring _ _ (kHom_mem_loc p x) _ (fun j => by simpa [div_eq_mul_inv] using hu j) g
end LateralTheory.EtaleTrace.Cov
