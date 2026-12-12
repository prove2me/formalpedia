-- Prove2me | Theorems.hex_10.hex_6d.Thm_GlobalTheory_Member_exists_cover_of_goodAt_all
-- name    : GlobalTheory.Member.exists_cover_of_goodAt_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:16:08.098799+00:00
-- url     : https://prove2.me/theorems/106d8d61-0791-5102-a80b-9f76908b00f9
-- title:
--   Member: exists cover of good At all
-- statement:
--   The Member construction uses the exists cover of good At all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOddLevelCover.lean#L10-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOddLevelCover.lean#L10-L71

import Mathlib
import Definitions.hex_82.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelAtOfKnownTheorem
import Definitions.hex_cb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDedFracLocalizationAway
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOddLevelCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc
open GlobalTheory GlobalTheory.Member

theorem GlobalTheory.Member.exists_cover_of_goodAt_all : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (l : Level H) (c : Coeff l), (∀ p : ℕ, p.Prime → l.GoodAt p) → ∃ (I : Type) (_ : Finite I) (R : I → Type) (_ : ∀ i, CommRing (R i)) (a : I → 𝓞 c.F) (b : ∀ i, 𝓞 c.F →+* R i) (ω : ∀ i, R i →+* c.F) (n : I → ℕ), IsCover (algebraMap (𝓞 c.F) c.F) R a b ω ∧ ∀ i, 3 ≤ n i ∧ Odd (n i) ∧ n i ∣ l.M ∧ a i = (n i : 𝓞 c.F) := by sorry
