-- Prove2me | Theorems.hex_2d.hex_ce.Thm_P2M_Formalism_BasicNotions_Examples__g_split_of_inj_e63ceb92cb31
-- name    : P2M_Formalism_BasicNotions_Examples__g_split_of_inj_e63ceb92cb31
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:05:24.049269+00:00
-- url     : https://prove2.me/theorems/2dce2784-b2e5-5170-8a17-f735d654c696
-- title:
--   P2 M Formalism Basic Notions Examples  g split of inj e63ceb92cb31: P2 M Formalism Basic Notions Examples  g split of inj e63ceb92cb31
-- statement:
--   The P2 M Formalism Basic Notions Examples  g split of inj e63ceb92cb31 construction uses the P2 M Formalism Basic Notions Examples  g split of inj e63ceb92cb31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L690-L698
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlacesOverNcardOfSplitInj.lean#L690-L698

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

theorem P2M_Formalism_BasicNotions_Examples__g_split_of_inj_e63ceb92cb31 (hinj : Function.Injective R.h)
    (hg : ∀ k, ¬ H.g k ∣ H.condN ∧ jacobiSym (-(H.q : ℤ)) (H.g k) = 1 ∧
      jacobiSym (-(H.d : ℤ)) (H.g k) = 1 ∧
      ((H.g k : ZMod (2 ^ (R.e + 2))) = 1 ∨ (H.g k : ZMod (2 ^ (R.e + 2))) = -1)) :
    ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«g_split_of_inj» := P2M_Formalism_BasicNotions_Examples__g_split_of_inj_e63ceb92cb31
