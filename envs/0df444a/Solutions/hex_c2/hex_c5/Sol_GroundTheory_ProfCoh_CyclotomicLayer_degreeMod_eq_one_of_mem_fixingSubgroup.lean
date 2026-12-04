-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.degreeMod_eq_one_of_mem_fixingSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:31:41.247087+00:00
-- url     : https://prove2.me/submissions/7b71f659-1bd5-4d1e-8f29-cbd7d573d846

import Mathlib
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees
import Definitions.hex_a9.hex_11.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BrauerSplitLayers
import Theorems.hex_96.hex_d3.Thm_GroundTheory_Global_Cyclotomic_degreeComponent_apply
import Theorems.hex_c5.hex_e2.Thm_GroundTheory_Global_Cyclotomic_modCharacter_eq_one
import Theorems.hex_7d.hex_ff.Thm_GroundTheory_Global_Cyclotomic_redUnits_character
import Theorems.hex_dc.hex_ad.Thm_GroundTheory_Global_Cyclotomic_toPadicInt_degree
import Theorems.hex_6b.hex_66.Thm_GroundTheory_Global_Cyclotomic_toZModPow_toPadicInt
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution (q : Nat.Primes) (a : ℕ) {σ : Gal(ℚ̄/ℚ)}
    (hσ : σ ∈ (rootsOfUnityField ((q : ℕ) ^ (a + unitsLevel (q : ℕ)))).fixingSubgroup) :
    degreeMod (primePowPNat (q : ℕ) a) σ = 1 := by
  have hq : Fact (q : ℕ).Prime := ⟨q.2⟩
  have : NeZero ((q : ℕ) ^ (a + unitsLevel (q : ℕ))) := ⟨pow_ne_zero _ q.2.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℚ̄ ((q : ℕ) ^ (a + unitsLevel (q : ℕ)))
  have hζmem : ζ ∈ rootsOfUnityField ((q : ℕ) ^ (a + unitsLevel (q : ℕ))) :=
    subset_adjoin ℚ _ hζ.pow_eq_one
  have h1 := modCharacter_eq_one hζ ((mem_fixingSubgroup_iff _ _).1 hσ ζ hζmem)
  have h2 : redUnits (q : ℕ) (a + unitsLevel (q : ℕ))
      (Units.map (toPadicInt (q : ℕ)).toMonoidHom (character σ)) = 1 := by
    apply Units.ext
    rw [redUnits_character, h1]
  apply Multiplicative.toAdd.injective
  rw [toAdd_degreeMod, toAdd_one, ← toZModPow_toPadicInt, toPadicInt_degree, degreeComponent_apply,
    toZModPow_padicUnitsLog, h2, map_one, toAdd_one]
  rfl
end GroundTheory.ProfCoh.CyclotomicLayer
