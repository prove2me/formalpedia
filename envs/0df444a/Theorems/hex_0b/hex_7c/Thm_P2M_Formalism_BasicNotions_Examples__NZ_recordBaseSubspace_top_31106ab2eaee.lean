-- Prove2me | Theorems.hex_0b.hex_7c.Thm_P2M_Formalism_BasicNotions_Examples__NZ_recordBaseSubspace_top_31106ab2eaee
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_recordBaseSubspace_top_31106ab2eaee
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:17:17.200315+00:00
-- url     : https://prove2.me/theorems/0b7cade7-860e-513c-9fb8-bf462ac08c26
-- title:
--   P2 M Formalism Basic Notions Examples  NZ record Base Subspace top 31106ab2eaee: P2 M Formalism Basic Notions Examples  NZ record Base Subspace top 31106ab2eaee
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ record Base Subspace top 31106ab2eaee construction uses the P2 M Formalism Basic Notions Examples  NZ record Base Subspace top 31106ab2eaee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L158-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L158-L159

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {R : Ranks} (D : Rows.Data R)

theorem P2M_Formalism_BasicNotions_Examples__NZ_recordBaseSubspace_top_31106ab2eaee {μ} (he : D.eOp μ = LinearMap.id) : D.V0 μ = ⊤ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«recordBaseSubspace_top» := P2M_Formalism_BasicNotions_Examples__NZ_recordBaseSubspace_top_31106ab2eaee
