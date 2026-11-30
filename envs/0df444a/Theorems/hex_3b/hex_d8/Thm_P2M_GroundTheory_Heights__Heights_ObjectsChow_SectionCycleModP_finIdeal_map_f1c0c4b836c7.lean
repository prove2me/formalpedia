-- Prove2me | Theorems.hex_3b.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_finIdeal_map_f1c0c4b836c7
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_finIdeal_map_f1c0c4b836c7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:13.92372+00:00
-- url     : https://prove2.me/theorems/3bd8e0e1-485e-5d8d-a2dd-47765cce4971
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P fin Ideal map f1c0c4b836c7: P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P fin Ideal map f1c0c4b836c7
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P fin Ideal map f1c0c4b836c7 construction uses the P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P fin Ideal map f1c0c4b836c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionCycleModP.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionCycleModP.lean#L32-L35

import Mathlib
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_23.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
variable {n : ℕ} {F : Type} [Field F]

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_finIdeal_map_f1c0c4b836c7 (J : Ideal (MRing (PBlk n))) :
    (IndefiniteRowSideFullHecke.ArithBezout.finIdeal J).map (MvPolynomial.map (Int.castRingHom F)) = J.map (red n F) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«SectionCycleModP».«finIdeal_map» := P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_finIdeal_map_f1c0c4b836c7
