-- Prove2me | Theorems.hex_24.hex_35.Thm_UpperTheory_V_Cu_RankFourTwistExistence_ac_mul
-- name    : UpperTheory.V.Cu.RankFourTwistExistence.ac_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:46:52.757598+00:00
-- url     : https://prove2.me/theorems/2435c386-ab90-5cbd-80e7-24176a3b4d29
-- title:
--   Rank Four Twist Existence: ac mul
-- statement:
--   The Rank Four Twist Existence construction uses the ac mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/EqOfRd.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/EqOfRd.lean#L15-L18

import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_OverOf4
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_75.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsSquareRootCharacter
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_DirGPowOne
import Definitions.hex_f1.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_EqOfRd
import Theorems.hex_f0.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_ac_mul
import Theorems.hex_28.hex_3b.Thm_GlobalTheory_FrameBiextId_ac_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.RankFourTwistExistence
variable {Γ O : Type} [Group Γ] [TopologicalSpace Γ] [CommRing O] {I : Ideal O} {γ δ : Γ →* Oˣ}

theorem UpperTheory.V.Cu.RankFourTwistExistence.ac_mul (h : AdicCont I fun g => (γ g : O)) (h' : AdicCont I fun g => (δ g : O)) :
    AdicCont I fun g => ((γ * δ) g : O) := by sorry
