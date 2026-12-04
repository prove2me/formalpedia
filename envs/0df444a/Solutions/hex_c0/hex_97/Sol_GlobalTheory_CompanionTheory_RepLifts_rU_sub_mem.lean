-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RepLifts.rU_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:34:12.140193+00:00
-- url     : https://prove2.me/submissions/32d3e68a-f9d6-44f8-93a2-aefaa4e0adac

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat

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
theorem _root_.solution (v : ∀ T : Q.FullSubcategory, T.obj.Bˣ)
    (hv : ∀ (T T' : Q.FullSubcategory) (f : T ⟶ T'), (v T' : T'.obj.B) - f.hom.φ (v T) ∈ T'.obj.J)
    {T T' : Q.FullSubcategory} (f : T ⟶ T') : (rU v f : T'.obj.B) - 1 ∈ T'.obj.J := by
  have e : (rU v f : T'.obj.B) - 1 = ((v T' : T'.obj.B) - f.hom.φ (v T)) *
      (((Units.map f.hom.φ.toMonoidHom (v T))⁻¹ : T'.obj.Bˣ) : T'.obj.B) := by
    have h1 : f.hom.φ (v T) * (((Units.map f.hom.φ.toMonoidHom (v T))⁻¹ : T'.obj.Bˣ) : T'.obj.B) = 1 :=
      Units.mul_inv (Units.map f.hom.φ.toMonoidHom (v T))
    rw [sub_mul, h1]
    rfl
  rw [e]
  exact T'.obj.J.mul_mem_right _ (hv T T' f)
end GlobalTheory.CompanionTheory.RepLifts
