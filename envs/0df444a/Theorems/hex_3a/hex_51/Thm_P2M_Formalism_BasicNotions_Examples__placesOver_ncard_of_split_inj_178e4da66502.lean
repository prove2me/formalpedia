-- Prove2me | Theorems.hex_3a.hex_51.Thm_P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_split_inj_178e4da66502
-- name    : P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_split_inj_178e4da66502
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:05:32.463187+00:00
-- url     : https://prove2.me/theorems/3a5153de-42fa-5b74-9f46-1302551bed45
-- title:
--   P2 M Formalism Basic Notions Examples  places Over ncard of split inj 178e4da66502: P2 M Formalism Basic Notions Examples  places Over ncard of split inj 178e4da66502
-- statement:
--   The P2 M Formalism Basic Notions Examples  places Over ncard of split inj 178e4da66502 construction uses the P2 M Formalism Basic Notions Examples  places Over ncard of split inj 178e4da66502 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L663-L682
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L663-L682

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} (H : Host R)

theorem P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_split_inj_178e4da66502 (hinj : Function.Injective R.h) (p : ℕ) [hp : Fact p.Prime]
    (hpN : ¬ p ∣ H.condN) (hjq : jacobiSym (-(H.q : ℤ)) p = 1) (hjd : jacobiSym (-(H.d : ℤ)) p = 1)
    (hpm : (p : ZMod (2 ^ (R.e + 2))) = 1 ∨ (p : ZMod (2 ^ (R.e + 2))) = -1) :
    (placesOver H.E p).ncard = Module.finrank ℚ H.E := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«placesOver_ncard_of_split_inj» := P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_split_inj_178e4da66502
