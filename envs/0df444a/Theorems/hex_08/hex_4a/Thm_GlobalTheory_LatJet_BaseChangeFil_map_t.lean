-- Prove2me | Theorems.hex_08.hex_4a.Thm_GlobalTheory_LatJet_BaseChangeFil_map_t
-- name    : GlobalTheory.LatJet.BaseChangeFil.map_t
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:45:50.252502+00:00
-- url     : https://prove2.me/theorems/084ae353-bfef-5ffb-84d8-16380a0c533d
-- title:
--   Base Change Fil: map t
-- statement:
--   The Base Change Fil construction uses the map t property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFamilyPullbackFirst.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFamilyPullbackFirst.lean#L31-L36

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_18.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismIsBaseChangeStatement
import Definitions.hex_4f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFiltrationSpannedCorrespondenceStatement
import Definitions.hex_e5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentDividedPowersCompatibleStatement
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyPullbackFirst
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult DividedPowers GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.BaseChangeFil
variable {R R' : Type} [CommRing R] [CommRing R'] {I : Type} [Fintype I] {n : ℕ}

theorem GlobalTheory.LatJet.BaseChangeFil.map_t (σ : R →+* R') (J : JetRing R I n) (J' : JetRing R' I n) (τ : J.B →+* J'.B)
    (hτ : ∀ x ν, J'.b.repr (τ x) ν = σ (J.b.repr x ν)) (i : I) : τ (J.t i) = J'.t i := by sorry
