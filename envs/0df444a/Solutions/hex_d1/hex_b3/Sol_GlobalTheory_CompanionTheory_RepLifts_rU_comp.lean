-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RepLifts.rU_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:35:31.41398+00:00
-- url     : https://prove2.me/submissions/3dde5901-eacc-457b-85b0-55557150a165

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat
import Theorems.hex_ec.hex_4d.Thm_GlobalTheory_CompanionTheory_RepLifts_grp1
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
theorem _root_.solution (v : ∀ T : Q.FullSubcategory, T.obj.Bˣ) {T T' T'' : Q.FullSubcategory} (f : T ⟶ T') (g : T' ⟶ T'') :
    rU v (f ≫ g) = Units.map g.hom.φ.toMonoidHom (rU v f) * rU v g := by
  have h : Units.map (f ≫ g).hom.φ.toMonoidHom (v T) =
      Units.map g.hom.φ.toMonoidHom (Units.map f.hom.φ.toMonoidHom (v T)) := rfl
  unfold rU
  rw [h, map_mul, map_inv]
  exact grp1 _ _ _
end GlobalTheory.CompanionTheory.RepLifts
