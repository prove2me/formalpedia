-- Prove2me | Theorems.hex_38.hex_4c.Thm_P2M_Formalism_BasicNotions_Examples__labelPolynomial_not_squarefree_16bd17994ecd
-- name    : P2M_Formalism_BasicNotions_Examples__labelPolynomial_not_squarefree_16bd17994ecd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:05:35.087597+00:00
-- url     : https://prove2.me/theorems/384c3971-2a50-56c9-9311-244c3ff83d38
-- title:
--   P2 M Formalism Basic Notions Examples  label Polynomial not squarefree 16bd17994ecd: P2 M Formalism Basic Notions Examples  label Polynomial not squarefree 16bd17994ecd
-- statement:
--   The P2 M Formalism Basic Notions Examples  label Polynomial not squarefree 16bd17994ecd construction uses the P2 M Formalism Basic Notions Examples  label Polynomial not squarefree 16bd17994ecd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleNewtypesIdempotentZero.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleNewtypesIdempotentZero.lean#L43-L44

import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_92.hex_ae.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsTameGen
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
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
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] Classical.propDecidable
variable (r g : ℕ)

theorem P2M_Formalism_BasicNotions_Examples__labelPolynomial_not_squarefree_16bd17994ecd [Fact g.Prime] (hr : 2 ≤ r) : ¬ Squarefree (lab0 r g) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«labelPolynomial_not_squarefree» := P2M_Formalism_BasicNotions_Examples__labelPolynomial_not_squarefree_16bd17994ecd
