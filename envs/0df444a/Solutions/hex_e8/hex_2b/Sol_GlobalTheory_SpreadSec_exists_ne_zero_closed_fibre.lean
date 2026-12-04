-- Prove2me | solution 1 for GlobalTheory.SpreadSec.exists_ne_zero_closed_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:21:17.117618+00:00
-- url     : https://prove2.me/submissions/4a93c7ef-1e14-4e3f-8de9-62a197d4cf16

import Mathlib
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_43.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZeroOfIsAffineOpen
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNeZeroClosedFibre
import Theorems.hex_fd.hex_64.Thm_GlobalTheory_SpreadSec_app_eq_zero
import Theorems.hex_3e.hex_5e.Thm_GlobalTheory_FlatSec_exists_comb_of_flat
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_45.hex_10.Thm_GlobalTheory_LBGerm_gs_zero
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_02.hex_bd.Thm_GlobalTheory_sec_eq_zero_and_hom_eq_of_thickenings
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SpreadSec
variable {X X' : Scheme.{0}}
namespace GlobalTheory.SpreadSec
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom] [GeometricallyConnected G.hom] (N : LB G.left), N.IsLB → (∃ s : LB.Sec (N.pull (pullback.fst G.hom (jK V))), (∃ j, s.f j ≠ 0)) → ∃ s : LB.Sec (N.pull (fstG (IsLocalRing.maximalIdeal V) 0 G).left), (∃ j, s.f j ≠ 0) := by
  intro V _ _ _ G _ _ _ _ _ N hN ⟨s, j, hj⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have h0 : ∀ σ : LB.Sec N, ∃ τ : LB.Sec N, DVR.SecIsMul G.hom (ϖ ^ (0 + 1)) σ τ := fun σ =>
    (ThickDiv.main V ϖ hϖ G N σ 0).1 (app_eq_zero hcon σ)
  have h1 : ∀ (n : ℕ) (σ : LB.Sec N), ∃ τ : LB.Sec N, DVR.SecIsMul G.hom (ϖ ^ (n + 1)) σ τ := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      intro σ
      obtain ⟨τ, hτ⟩ := ih σ
      obtain ⟨ρ, hρ⟩ := h0 τ
      refine ⟨ρ, fun k => ?_⟩
      have e₁ : σ.f k = AbLaw.cst G.hom _ (ϖ ^ (n + 1)) * τ.f k := hτ k
      have e₂ : τ.f k = AbLaw.cst G.hom _ (ϖ ^ (0 + 1)) * ρ.f k := hρ k
      change σ.f k = AbLaw.cst G.hom _ (ϖ ^ (n + 1 + 1)) * ρ.f k
      rw [e₁, e₂, ← _root_.mul_assoc, ← map_mul, ← pow_add]
  have h2 : ∀ (σ : LB.Sec N) k, σ.f k = 0 := fun σ =>
    (sec_eq_zero_and_hom_eq_of_thickenings V (IsLocalRing.maximalIdeal V)
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge G).1 N hN σ fun n =>
        (ThickDiv.main V ϖ hϖ G N σ n).2 (h1 n σ)
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : QuasiSeparatedSpace G.left := quasiSeparatedSpace_of_quasiSeparated G.hom
  obtain ⟨n, c, u, hu⟩ := FlatSec.exists_comb_of_flat V (FractionRing V) (algebraMap V _)
    (RingHom.flat_algebraMap_iff.2 inferInstance) G.left G.hom _ _ _
    (IsPullback.of_hasPullback G.hom (jK V)) N hN s
  refine hj (fn_ext fun z hz => ?_)
  have hz' : pullback.fst G.hom (jK V) z ∈ N.U (j PUnit.unit) := Set.mem_iInter.1 hz PUnit.unit
  rw [LBGerm.gs_zero _ z _ hz]
  refine (hu z (j PUnit.unit) hz').trans (Finset.sum_eq_zero fun i _ => ?_)
  rw [h2, LBGerm.gs_zero _ z _ hz', mul_zero]
end GlobalTheory.SpreadSec
