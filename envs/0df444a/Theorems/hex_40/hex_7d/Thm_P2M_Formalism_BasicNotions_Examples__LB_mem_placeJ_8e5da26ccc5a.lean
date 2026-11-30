-- Prove2me | Theorems.hex_40.hex_7d.Thm_P2M_Formalism_BasicNotions_Examples__LB_mem_placeJ_8e5da26ccc5a
-- name    : P2M_Formalism_BasicNotions_Examples__LB_mem_placeJ_8e5da26ccc5a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T23:52:37.434451+00:00
-- url     : https://prove2.me/theorems/407daca8-b6d7-4379-b35c-2943c424c4ad
-- title:
--   P2 M Formalism Basic Notions Examples  LB mem place J 8e5da26ccc5a: P2 M Formalism Basic Notions Examples  LB mem place J 8e5da26ccc5a
-- statement:
--   The P2 M Formalism Basic Notions Examples  LB mem place J 8e5da26ccc5a construction uses the P2 M Formalism Basic Notions Examples  LB mem place J 8e5da26ccc5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocA.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocA.lean#L61-L62

import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_3a.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LB
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Pointwise
variable (l : ℕ) [hl : Fact l.Prime]
variable {l} {Ω : Type} [Field Ω]

theorem P2M_Formalism_BasicNotions_Examples__LB_mem_placeJ_8e5da26ccc5a (j : Ω →+* PadicAlgCl l) (x : Ω) : x ∈ placeJ j ↔ ‖j x‖ ≤ 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«LB».«mem_placeJ» := P2M_Formalism_BasicNotions_Examples__LB_mem_placeJ_8e5da26ccc5a
