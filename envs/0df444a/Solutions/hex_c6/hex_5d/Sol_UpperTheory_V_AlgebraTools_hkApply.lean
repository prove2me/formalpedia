-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.hkApply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:27:10.667145+00:00
-- url     : https://prove2.me/submissions/18b762f4-1a66-449f-8d76-83575a04dba4

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_0a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_DcSumEqOfMk
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
import Theorems.hex_28.hex_00.Thm_UpperTheory_V_Hi_dcSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
private theorem hkApply_dc_congr {A G M : Type} [CommRing A] [Group G] [AddCommGroup M] [Module A M]
    (ρ : Representation A G M) (K K' : Subgroup G) {x y : G}
    (h : MulAction.orbit K (x : G ⧸ K') = MulAction.orbit K (y : G ⧸ K')) :
    dc ρ K K' x = dc ρ K K' y := by
  unfold dc
  rw [h]
private theorem hkApply_orbit {G : Type} [Group G] (K K' : Subgroup G) (x : G) {a b : G} (ha : a ∈ K) (hb : b ∈ K') :
    MulAction.orbit K ((a * x * b : G) : G ⧸ K') = MulAction.orbit K (x : G ⧸ K') := by
  have h1 : ((a * x * b : G) : G ⧸ K') = (⟨a, ha⟩ : K) • (x : G ⧸ K') := by
    rw [QuotientGroup.mk_mul_of_mem _ hb]
    rfl
  rw [h1, MulAction.orbit_smul]
end

set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution :
    ∀ (A G M : Type) [CommRing A] [Group G] [AddCommGroup M] [Module A M] (ρ : Representation A G M) (K K' : Subgroup G) (x : G), FinOrb K K' x → (∀ v : fixd ρ K', (hk2 ρ K K' x v : M) = dc ρ K K' x v) ∧ (∀ s : Finset G, (∀ y ∈ s, (y : G ⧸ K') ∈ MulAction.orbit K (x : G ⧸ K')) → (∀ q ∈ MulAction.orbit K (x : G ⧸ K'), ∃! y, y ∈ s ∧ (y : G ⧸ K') = q) → ∀ v : fixd ρ K', (hk2 ρ K K' x v : M) = ∑ y ∈ s, ρ y v) ∧ ∀ a ∈ K, ∀ b ∈ K', hk2 ρ K K' (a * x * b) = hk2 ρ K K' x := by
  intro A G M _ _ _ _ ρ K K' x hfin
  obtain ⟨h1, h2, -⟩ := UpperTheory.V.Hi.dcSum A G M ρ K K' x hfin
  have hv : ∀ v : fixd ρ K', (hk2 ρ K K' x v : M) = dc ρ K K' x v := by
    intro v
    unfold hk2
    rw [dif_pos h2]
    rfl
  refine ⟨hv, fun s hs hu v => ?_, fun a ha b hb => ?_⟩
  · rw [hv, h1 s hs hu v v.2]
  · have h := hkApply_dc_congr ρ K K' (hkApply_orbit K K' x ha hb)
    unfold hk2
    rw [h]
end UpperTheory.V.AlgebraTools
