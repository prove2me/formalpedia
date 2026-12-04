-- Prove2me | solution 1 for GlobalTheory.RigidGeneric.exists_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:48:45.151189+00:00
-- url     : https://prove2.me/submissions/534da2d4-3f4d-4b6e-8966-8947b30268c7

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_d2.hex_87.Thm_GlobalTheory_RigidGeneric_exists_pulls
import Theorems.hex_8b.hex_3d.Thm_GlobalTheory_RigidGeneric_exists_iso_inv
import Theorems.hex_a5.hex_ee.Thm_GlobalTheory_RigidGeneric_exists_reindex
import Theorems.hex_2d.hex_fd.Thm_GlobalTheory_RigidGeneric_exists_scale
import Theorems.hex_1d.hex_71.Thm_GlobalTheory_RigidGeneric_pulls_of_secScal
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_e4.hex_82.Thm_GlobalTheory_RigidGeneric_inv_gen
import Theorems.hex_f1.hex_13.Thm_GlobalTheory_RigidGeneric_gen_over
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidGeneric
open GlobalTheory.SecRingIso ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  (U : Unif I D A G)
namespace GlobalTheory.RigidGeneric
theorem _root_.solution : ∃ (w : LB.Iso (U.LG.L.pull (pullback.fst G.hom (jK R))) (A.L.pull U.gen.hom.left))
    (v : LB.Iso A.L (U.LG.L.pull (U.gen.inv.left ≫ pullback.fst G.hom (jK R)))), PGen w ∧ PGen v ∧
    (∀ (Z : Scheme.{0}) (r : Z ⟶ A.A.left) (z : Z) (j : U.LG.L.ι) (i : A.L.ι),
      pullback.fst G.hom (jK R) (U.gen.inv.left (r z)) ∈ U.LG.L.U j → r z ∈ A.L.U i →
      Geo.Tor.gw v r z j i = (Geo.Tor.gw w (r ≫ U.gen.inv.left) z i (fun _ => j))⁻¹) ∧
    ∀ k, 1 ≤ k → ∀ a : H0 A.L k, ∃ c : R, c ≠ 0 ∧ ∃ (σ : H0 U.LG.L k) (b : H0 A.L k), Pulls v σ b ∧
      fn b = consts A.L A.A.hom (algebraMap R _ c) * fn a := by
  obtain ⟨w, hw⟩ := LBIso.symm U.ext
  have hw := (isGen_iff w).1 hw
  obtain ⟨v, hv, e⟩ := exists_iso_inv U.LG.isLB A.isLB (inv_gen U) w hw
  refine ⟨w, v, hw, hv, e, fun k hk a => ?_⟩
  obtain ⟨s, hs⟩ := exists_pulls A.isLB (pull_isLB U.LG.isLB _) hw a
  obtain ⟨t, ht⟩ := exists_reindex s
  obtain ⟨E, ⟨c, hc, σ, -, h, -⟩, -⟩ := (U.expand k hk).1 t
  obtain ⟨b, hb⟩ := exists_scale A.A.hom a (algebraMap R _ c)
  exact ⟨c, hc, σ, b, pulls_of_secScal U.LG.isLB (inv_gen U) e hs ht (gen_over U) h hb, hb⟩
end GlobalTheory.RigidGeneric
