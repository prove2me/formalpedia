-- Prove2me | Theorems.hex_1b.hex_a2.Thm_GlobalTheory_TamPos_fg_lieLat
-- name    : GlobalTheory.TamPos.fg_lieLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:56:29.280789+00:00
-- url     : https://prove2.me/theorems/1ba25b1a-db1e-55f1-8731-8dbf13b9e5e1
-- title:
--   Tam Pos: fg lie Lat
-- statement:
--   The Tam Pos construction uses the fg lie Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeIntegralIndex.lean#L211-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeIntegralIndex.lean#L211-L238

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
noncomputable section
open GlobalTheory GlobalTheory.TamPos
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
local notation "F" => maximalRealSubfield E

theorem GlobalTheory.TamPos.fg_lieLat (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (hfg : Λ.FG)
    (hspan : Submodule.span E (Λ : Set (Fin r → E)) = ⊤) : AddGroup.FG (lieLat G Λ) := by sorry
