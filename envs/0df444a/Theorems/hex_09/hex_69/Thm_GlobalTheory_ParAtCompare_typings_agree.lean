-- Prove2me | Theorems.hex_09.hex_69.Thm_GlobalTheory_ParAtCompare_typings_agree
-- name    : GlobalTheory.ParAtCompare.typings_agree
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:55:47.135179+00:00
-- url     : https://prove2.me/theorems/09695dea-a291-5406-ab0c-21a0267ea44c
-- title:
--   Par At Compare: typings agree
-- statement:
--   The Par At Compare construction uses the typings agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HalfOfPrimesIffLevelPb.lean#L65-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HalfOfPrimesIffLevelPb.lean#L65-L77

import Mathlib
import Definitions.hex_84.hex_a8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreAt
import Definitions.hex_5f.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfLevelCoefficients
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalfOfPrimesIffLevelPb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ParAtCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.ParAtCompare.typings_agree (D : D7) :
    (∀ l : {l : Level (hostOfRecord D) // l.M = D.host.g 0 * D.host.g 1 ∧ l.A = 1}, (levelEquivHalf D l).1 = l.1.Mb) ∧
    (∀ (hF : OFull D) (hz : OZeta D) (hN : N1ab)
      (l : {l : Level (hostOfRecord D) // l.M = D.host.g 0 * D.host.g 1 ∧ l.A = 1}),
      Formalism.L2.Pj.parAt D hF hz hN l.1 l.2 =
        HalfLevelCoefficients.parAt D hF hz hN (levelEquivHalf D l).1 (levelEquivHalf D l).2) ∧
    (∀ (hF : OFull D) (hz : OZeta D) (hN : N1ab) (Mb : {Mb : Ideal (𝓞 D.host.E) // HalfLevelCoefficients.IsHalf D Mb}),
      Formalism.L2.Pj.parAt D hF hz hN ((levelEquivHalf D).symm Mb).1 ((levelEquivHalf D).symm Mb).2 =
        HalfLevelCoefficients.parAt D hF hz hN Mb.1 Mb.2) ∧
    (∀ pb, LevelPb D pb ↔ HalfLevelCoefficients.IsHalf D (HalfLevelCoefficients.halfOf D pb)) ∧
    (HalfLevelCoefficients.HalfOfPrimes D ↔ ∀ pb, HalfLevelCoefficients.PrimesOver D pb → LevelPb D pb) := by sorry
