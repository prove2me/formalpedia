-- Prove2me | solution 1 for LateralTheory.KummerTheory.BockCut.red_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:31:08.281354+00:00
-- url     : https://prove2.me/submissions/87bd4dff-8a8b-4377-ae6e-2353c1c3778c

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_60.hex_f6.Def_Development_EtaleCohomology_TateTwists_PrimitiveRootsOfUnityBasicIdentities
import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_c4.hex_5d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiSectionCriteria
import Definitions.hex_3a.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocallyLifts
import Definitions.hex_e3.hex_72.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosure
import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
import Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveHomExtendsAlongQuasiIso
import Definitions.hex_bb.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapOnClasses
import Definitions.hex_2c.hex_09.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapCompCompatible
import Definitions.hex_ca.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleRootsOfUnityReductionMapGenerator
import Definitions.hex_ae.hex_fe.Def_Development_EtaleCohomology_TateTwists_EtaleRestrictScalarsResolutionCompatible
import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.BockCut
namespace LateralTheory.KummerTheory.BockCut
theorem _root_.solution (hP : LateralTheory.EtaleFoundations.PrimitiveRootsOfUnityBasicIdentities) (hE : TwExt) {Q q r : ℕ} [NeZero Q] (h1 : q ∣ Q) (h2 : r ∣ q) {i : ℤ}
    {π₁ : TZ Q i ⟶ TZ q i} {π₂ : TZ q i ⟶ TZ r i} {π₃ : TZ Q i ⟶ TZ r i} (a : IsRed Q q i π₁) (b : IsRed q r i π₂)
    (c : IsRed Q r i π₃) : π₁ ≫ π₂ = π₃ := by
  have : NeZero q := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) h1⟩
  refine hE Q i _ _ _ fun U ζ => ?_
  obtain ⟨ξ, hξ⟩ := (hP Q Γ(U, ⊤)).2.2.2.2.2 q h1 ζ
  obtain ⟨η, hη⟩ := (hP q Γ(U, ⊤)).2.2.2.2.2 r h2 ξ
  have h : η.1 = ζ.1 ^ (Q / r) := by rw [hη, hξ, ← pow_mul, Nat.div_mul_div h1 h2]
  rw [c U ζ η h, ← b U ξ η hη, ← a U ζ ξ hξ]
  rfl
end LateralTheory.KummerTheory.BockCut
