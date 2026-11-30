-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.nonempty_cechH_equiv_H_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:58:28.209647+00:00
-- url     : https://prove2.me/submissions/1d6d0497-d9a2-431c-a085-2c6a8514f11e

import Mathlib
import Definitions.hex_34.hex_ca.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistAway
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_73.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjCechModel
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Theorems.hex_f9.hex_9f.Thm_GroundTheory_Arith_SchemeCoh_isCoverSystem_affineUnder
import Theorems.hex_a1.hex_63.Thm_GroundTheory_Arith_SchemeCoh_goodAcyclic_twist
import Theorems.hex_22.hex_e0.Thm_GroundTheory_Arith_SchemeCoh_inter_basicOpen_eq
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_eb.hex_30.Thm_GroundTheory_Arith_SchemeCoh_inter_le
import Theorems.hex_cf.hex_5e.Thm_GroundTheory_Arith_SchemeCoh_nonempty_cechH_equiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
universe w w' u
noncomputable section
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]
open ProjTwist
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {ι : Type w} (v : ι → A) (hv : ∀ j, v j ∈ 𝒜 1)
    (hcov : ⨆ j, Proj.basicOpen 𝒜 (v j) = ⊤) (k : ℤ) (p : ℕ)
    [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (Proj 𝒜).toTopCat) AddCommGrpCat.{u})] :
    Nonempty (cechH (modulesAb (twistingSheaf 𝒜 k)).obj
      (X := (Proj 𝒜).toTopCat) (fun j => Proj.basicOpen 𝒜 (v j)) p ≃+
        Sheaf.H.{w'} (modulesAb (twistingSheaf 𝒜 k)) p) := by
  refine nonempty_cechH_equiv (isCoverSystem_affineUnder v) _ hcov (fun {m} i => ⟨?_, ⟨i 0,
    inter_le _ i 0⟩⟩) p _ (goodAcyclic_twist v hv k)
  rw [inter_basicOpen_eq]
  have hmem : ∏ a, v (i a) ∈ 𝒜 (m + 1) := by
    have := SetLike.prod_mem_graded 𝒜 (fun _ => 1) (fun a => v (i a))
      (F := (Finset.univ : Finset (Fin (m + 1)))) (fun a _ => hv (i a))
    simpa using this
  exact Proj.isAffineOpen_basicOpen 𝒜 _ hmem (Nat.succ_pos m)
end GroundTheory.Arith.SchemeCoh
