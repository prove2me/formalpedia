-- Prove2me | Theorems.hex_37.hex_c1.Thm_P2M_GlobalTheory_LatJet_JetRing___algebraMap_25a3056f84ae
-- name    : P2M_GlobalTheory_LatJet_JetRing___algebraMap_25a3056f84ae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:16:05.631653+00:00
-- url     : https://prove2.me/theorems/37c180f8-0541-5df9-9679-42c8c775521d
-- title:
--   P2 M Global Theory Lat Jet Jet Ring   algebra Map 25a3056f84ae: P2 M Global Theory Lat Jet Jet Ring   algebra Map 25a3056f84ae
-- statement:
--   The P2 M Global Theory Lat Jet Jet Ring   algebra Map 25a3056f84ae construction uses the P2 M Global Theory Lat Jet Jet Ring   algebra Map 25a3056f84ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetGroupMorphismBaseChange.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetGroupMorphismBaseChange.lean#L17-L20

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_f6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetGroupMorphismBaseChange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.LatVal GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet

theorem P2M_GlobalTheory_LatJet_JetRing___algebraMap_25a3056f84ae {R : Type} [CommRing R] {I : Type} [Fintype I] {n : ℕ} (J : JetRing R I n) (r : R) :
    J.π (algebraMap R J.B r) = r := by sorry

alias «GlobalTheory».«LatJet».«JetRing».«π_algebraMap» := P2M_GlobalTheory_LatJet_JetRing___algebraMap_25a3056f84ae
