-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RepLifts.lg_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:35:22.558737+00:00
-- url     : https://prove2.me/submissions/81132cfd-9ae6-451f-877c-e4aedb994c2e

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat
import Theorems.hex_84.hex_0c.Thm_GlobalTheory_CompanionTheory_RepLifts_grp2
import Theorems.hex_c0.hex_97.Thm_GlobalTheory_CompanionTheory_RepLifts_rU_sub_mem
import Theorems.hex_22.hex_33.Thm_GlobalTheory_CompanionTheory_RepLifts_map_sub_mem
import Theorems.hex_2a.hex_ba.Thm_GlobalTheory_CompanionTheory_RepLifts_plog_map_unit
import Theorems.hex_c6.hex_58.Thm_GlobalTheory_CompanionTheory_ConeZcls_inv_sub
import Theorems.hex_1c.hex_c9.Thm_GlobalTheory_CompanionTheory_ConeZcls_mul_sub_mem
import Theorems.hex_0a.hex_45.Thm_GlobalTheory_CompanionTheory_ConeZcls_plog_inv
import Theorems.hex_6c.hex_ec.Thm_GlobalTheory_CompanionTheory_ConeZcls_plog_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RepLifts
open GlobalTheory.CompanionTheory.CupRep
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {Q : ObjectProperty (Thick (smFun X q))}
open GlobalTheory.CompanionTheory.ConeZcls
namespace GlobalTheory.CompanionTheory.RepLifts
theorem _root_.solution (s : ℕ) (hs : ∀ T : Q.FullSubcategory, T.obj.pdPow s = ⊥) (v e : ∀ T : Q.FullSubcategory, T.obj.Bˣ)
    (hv : ∀ (T T' : Q.FullSubcategory) (f : T ⟶ T'), (v T' : T'.obj.B) - f.hom.φ (v T) ∈ T'.obj.J)
    (he : ∀ T : Q.FullSubcategory, (e T : T.obj.B) - 1 ∈ T.obj.J)
    {T T' : Q.FullSubcategory} (f : T ⟶ T') :
    lg s (fun T => v T * e T) f = lg s v f +
      (plogK T'.obj.δ s ((e T' : T'.obj.B) - 1) - f.hom.φ (plogK T.obj.δ s ((e T : T.obj.B) - 1))) := by
  have h : rU (fun T => v T * e T) f = rU v f * e T' * (Units.map f.hom.φ.toMonoidHom (e T))⁻¹ := by
    unfold rU
    rw [map_mul]
    exact grp2 _ _ _ _
  have hr := rU_sub_mem v hv f
  have hm := map_sub_mem f.hom (e T) (he T)
  unfold lg
  rw [h, plog_mul _ s (hs _) _ _ (mul_sub_mem _ _ _ hr (he T')) (inv_sub _ _ hm),
    plog_mul _ s (hs _) _ _ hr (he T'), plog_inv _ s (hs _) _ hm, plog_map_unit f.hom s _ (he T)]
  ring
end GlobalTheory.CompanionTheory.RepLifts
