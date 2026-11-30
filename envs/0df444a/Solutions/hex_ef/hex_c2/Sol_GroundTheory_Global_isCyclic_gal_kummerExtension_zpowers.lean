-- Prove2me | solution 1 for GroundTheory.Global.isCyclic_gal_kummerExtension_zpowers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:37.656661+00:00
-- url     : https://prove2.me/submissions/8878639b-1b0d-4f87-8ae5-cc279258dca2

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IntermediateField GroundTheory.ProfCoh
open IdeleNorm SemiLocal
open scoped NumberField.LiesOver
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]
variable [HasEnoughRootsOfUnity K n] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
namespace GroundTheory.Global
theorem _root_.solution (y : Kˣ) :
    IsCyclic Gal(kummerExtension K n Ω (Subgroup.zpowers y)/K) := by
  set Δ := Subgroup.zpowers y
  let q : Δ ⧸ (unitsPow K n).subgroupOf Δ := ((⟨y, Subgroup.mem_zpowers y⟩ : Δ) : _)
  let ev : ((Δ ⧸ (unitsPow K n).subgroupOf Δ) →* rootsOfUnity n K) →* rootsOfUnity n K :=
    { toFun := fun φ ↦ φ q
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := by
    intro φ ψ h
    refine MonoidHom.ext fun c ↦ ?_
    induction c using QuotientGroup.induction_on with
    | H a =>
      obtain ⟨_, k, rfl⟩ := a
      have ha : ((⟨y ^ k, k, rfl⟩ : Δ) : Δ ⧸ (unitsPow K n).subgroupOf Δ) = q ^ k := by
        rw [← QuotientGroup.mk_zpow]
        rfl
      rw [ha, map_zpow, map_zpow]
      exact congrArg (· ^ k) h
  exact isCyclic_of_injective (ev.comp (kummerExtensionGalEquiv K n Ω Δ).toMonoidHom)
    (hev.comp (kummerExtensionGalEquiv K n Ω Δ).injective)
end GroundTheory.Global
