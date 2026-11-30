-- Prove2me | Theorems.hex_34.hex_64.Thm_P2M_Formalism_BasicNotions_Examples__NZ_buDefQ_of_c155c2c89675
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_buDefQ_of_c155c2c89675
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:58:44.243153+00:00
-- url     : https://prove2.me/theorems/3464110d-34c8-491d-a4c5-9692a5143104
-- title:
--   P2 M Formalism Basic Notions Examples  NZ bu Def Q of c155c2c89675: P2 M Formalism Basic Notions Examples  NZ bu Def Q of c155c2c89675
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ bu Def Q of c155c2c89675 construction uses the P2 M Formalism Basic Notions Examples  NZ bu Def Q of c155c2c89675 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowC.lean#L167-L171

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_buDefQ_of_c155c2c89675 (he : D.eOp D.mu0 = LinearMap.id) (hi : Function.Bijective (D.iota D.mu0))
    (h : ∀ u φ F, D.Bu u φ (D.iota D.mu0 F) = D.perCol u D.mu0 φ F) : Rows.BuDefQ D := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«buDefQ_of» := P2M_Formalism_BasicNotions_Examples__NZ_buDefQ_of_c155c2c89675
