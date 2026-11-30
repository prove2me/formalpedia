-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_prodCochain_mem_38a501f571ef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:42:23.868361+00:00
-- url     : https://prove2.me/submissions/0430d474-efa0-4c88-9735-4312c0b22c48

import Mathlib
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_c5.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
import Theorems.hex_89.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_cellRes_locMul_68ebc13c6f2a
import Theorems.hex_15.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_locMul_mem_76973962ddbb
import Theorems.hex_73.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_cechD_zero_apply_uniform_8eea34c04013
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_6f.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_res_eq_of_cechD_51c1bf112f18
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {W : Ideal (MRingOver S ι)}
variable (T : Submonoid (MRingOver S ι))
variable {T}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
theorem _root_.solution (hW : W ≤ Module.annihilator (MRingOver S ι) M) {𝓜 : (K → ℤ) → Submodule S M}
    (h𝓜 : KH.IsMGraded S ι 𝓜) {d n : K → ℤ} {u : KH.CechC S ι (MRingOver S ι ⧸ W) 0} {z : KH.CechC S ι M 0}
    (hu : u ∈ KH.cechZc ι (KH.quotPart S W) n 0) (hz : z ∈ KH.cechZc ι 𝓜 d 0) :
    prodCochain hW u z ∈ KH.cechZc ι 𝓜 (d + n) 0 := by
  refine ⟨Submodule.mem_pi.mpr fun J _ => locMul_mem hW h𝓜 (Submodule.mem_pi.mp hu.1 J (Set.mem_univ _))
    (Submodule.mem_pi.mp hz.1 J (Set.mem_univ _)), LinearMap.mem_ker.mpr ?_⟩
  funext I
  obtain ⟨J₁, J₂, σ, hσ, hd⟩ := cechD_zero_apply_uniform (S := S) I
  have hu' := GenTwistGenerated.res_eq_of_cechD hσ (hd _ u) (LinearMap.mem_ker.mp hu.2)
  have hz' := GenTwistGenerated.res_eq_of_cechD hσ (hd _ z) (LinearMap.mem_ker.mp hz.2)
  rw [hd]
  simp only [prodCochain, cellRes_locMul, hu', hz', sub_self]
  exact zsmul_zero σ
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
