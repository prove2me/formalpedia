-- Prove2me | solution 1 for GlobalTheory.LB.exists_isFrame_of_invertible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:15:23.844363+00:00
-- url     : https://prove2.me/submissions/26020419-3110-4198-bf7d-95d2a884a21c

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_fd.hex_fe.Thm_GlobalTheory_LB_isFrame_of_bijective
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_QCoh_isLocalizedModule_resBasicOpen
import Theorems.hex_9b.hex_fc.Thm_GlobalTheory_bijective_toSpanSingleton_of_isBaseChange
import Theorems.hex_8d.hex_17.Thm_GlobalTheory_exists_sum_dual_apply_eq_one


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
theorem _root_.solution [F.IsQuasicoherent] (hU : IsAffineOpen U)
    [Module.Invertible Γ(X, U) Γ(F, U)] {x : X} (hx : x ∈ U) :
    ∃ (V : X.Opens) (_ : x ∈ V) (e : Γ(F, V)), IsFrame e := by
  obtain ⟨s, hs⟩ := exists_sum_dual_apply_eq_one Γ(X, U) Γ(F, U)
  have hspan : Ideal.span {a : Γ(X, U) | ∃ (ξ : Module.Dual Γ(X, U) Γ(F, U)) (m : Γ(F, U)),
      ξ m = a} = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hs]
    exact sum_mem fun p _ => Ideal.subset_span ⟨p.1, p.2, rfl⟩
  obtain ⟨⟨_, ξ, m, rfl⟩, hxV⟩ := Opens.mem_iSup.1 (hU.self_le_iSup_basicOpen_iff.2 hspan hx)
  have := hU.isLocalization_basicOpen (ξ m)
  have := QCoh.isLocalizedModule_resBasicOpen F hU (ξ m)
  exact ⟨X.basicOpen (ξ m), hxV, QCoh.resBasicOpen F (ξ m) m,
    isFrame_of_bijective (hU.basicOpen _) (bijective_toSpanSingleton_of_isBaseChange ξ m _
      (IsLocalizedModule.isBaseChange (.powers (ξ m)) _ _)
      (IsLocalization.Away.algebraMap_isUnit (ξ m)))⟩
end GlobalTheory.LB
