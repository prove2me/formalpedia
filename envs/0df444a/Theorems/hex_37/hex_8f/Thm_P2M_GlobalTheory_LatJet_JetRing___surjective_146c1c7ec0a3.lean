-- Prove2me | Theorems.hex_37.hex_8f.Thm_P2M_GlobalTheory_LatJet_JetRing___surjective_146c1c7ec0a3
-- name    : P2M_GlobalTheory_LatJet_JetRing___surjective_146c1c7ec0a3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:07:38.654939+00:00
-- url     : https://prove2.me/theorems/378fb719-92fb-587a-b49c-469250ce03f9
-- title:
--   P2 M Global Theory Lat Jet Jet Ring   surjective 146c1c7ec0a3: P2 M Global Theory Lat Jet Jet Ring   surjective 146c1c7ec0a3
-- statement:
--   The P2 M Global Theory Lat Jet Jet Ring   surjective 146c1c7ec0a3 construction uses the P2 M Global Theory Lat Jet Jet Ring   surjective 146c1c7ec0a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetMorphismIsBaseChange.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetMorphismIsBaseChange.lean#L29-L30

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentCompatibility
import Definitions.hex_43.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismIsBaseChange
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult DividedPowers GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet
open GlobalTheory.Published GlobalTheory.Published.AbelianDeRham TensorProduct
variable {R : Type} [CommRing R] {I : Type} [Fintype I] {n : ℕ}

theorem P2M_GlobalTheory_LatJet_JetRing___surjective_146c1c7ec0a3 (J : JetRing R I n) : Function.Surjective J.π := by sorry

alias «GlobalTheory».«LatJet».«JetRing».«π_surjective» := P2M_GlobalTheory_LatJet_JetRing___surjective_146c1c7ec0a3
