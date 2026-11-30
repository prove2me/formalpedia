-- Prove2me | solution 1 for GlobalTheory.LB.exists_genSec_eq_iff_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:08:25.131975+00:00
-- url     : https://prove2.me/submissions/2635defc-6afc-4c9e-b562-bac7097bce5b

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_ce.hex_2b.Thm_GlobalTheory_LB_isFrame_ofSec_iff
import Theorems.hex_13.hex_2b.Thm_GlobalTheory_LB_isFrame_iff_bijective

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {F : X.Modules} {U : X.Opens} {L M : LB X}
namespace GlobalTheory.LB
theorem _root_.solution [IsAffine X] (hL : L.IsLB) (σ : LB.Sec L) :
    (∃ (t : LB.Gen L) (ht : t.IsGen), DVR.genSec t ht = σ) ↔
      Function.Bijective fun a : Γ(X, ⊤) => a • σ := by
  have := isQuasicoherent_toMod hL
  have : (fun a : Γ(X, ⊤) => a • ofSec σ ⊤) =
      (globalEquiv L).symm ∘ fun a : Γ(X, ⊤) => a • σ := funext fun a =>
    (map_smul (globalEquiv L).symm a σ).symm
  rw [← isFrame_ofSec_iff hL, isFrame_iff_bijective (isAffineOpen_top X), this,
    (globalEquiv L).symm.bijective.of_comp_iff']
end GlobalTheory.LB
