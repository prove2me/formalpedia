-- Prove2me | Theorems.hex_2f.hex_98.Thm_UpperTheory_Gal_Ord_estep
-- name    : UpperTheory.Gal.Ord.estep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:02:48.716006+00:00
-- url     : https://prove2.me/theorems/2f980c0e-1e55-5bc0-92c5-689c478c8eda
-- title:
--   Ord: estep
-- statement:
--   The Ord construction uses the estep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/DualZeroOfSpan.lean#L118-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/DualZeroOfSpan.lean#L118-L128

import Definitions.hex_ae.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_IsConst
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_6d.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_DualZeroOfSpan
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES UpperTheory.Gal.Ord
open scoped TensorProduct

theorem UpperTheory.Gal.Ord.estep :
    ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N : ℕ) (w : Ideal (𝓞 D.F)) (f : ℕ), 0 < f → ∀ (π : Par p w f)
      (k : Type) [Field k] (hk : (p : k) = 0) (hT : (p : DualNumber k) = 0) (s₀ : Sp k ⟶ Sp R) (s' : Sp (DualNumber k) ⟶ Sp R) (o₀ : Obj b N s₀) (o' : Obj b N s')
      (m : ObjMap o₀ o' (spMap (TrivSqZeroExt.fstHom k k k).toRingHom)), NOo hT o' π →
      ∀ x : HdR o₀.A, (∀ z, x (coh o₀ π.g ((frobDR p k hk o₀.A)^[f] z)) = 0) → IsFilLift m.cart (hom o₀ π.ε x) 0 := by sorry
