-- Prove2me | Theorems.hex_45.hex_98.Thm_P2M_Formalism_BasicNotions_Examples__NZ_GatBasis_d_eq_728d917d38a8
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_GatBasis_d_eq_728d917d38a8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:55.543131+00:00
-- url     : https://prove2.me/theorems/459895e1-7869-5b56-b104-433350589a34
-- title:
--   P2 M Formalism Basic Notions Examples  NZ Gat Basis d eq 728d917d38a8: P2 M Formalism Basic Notions Examples  NZ Gat Basis d eq 728d917d38a8
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ Gat Basis d eq 728d917d38a8 construction uses the P2 M Formalism Basic Notions Examples  NZ Gat Basis d eq 728d917d38a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColA.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColA.lean#L84-L90

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_e6.hex_22.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField Formalism.MainNotions.G
open Formalism.BasicNotions.Examples₂.NZ.GatBasis
variable {D : D7} (B : GatBasis D)
include B

theorem P2M_Formalism_BasicNotions_Examples__NZ_GatBasis_d_eq_728d917d38a8 (u w hg) (hinj : Function.Injective (algebraMap (D.gat u w hg).O (D.gat u w hg).Kf)) :
    (D.gat u w hg).d = Fintype.card ((D.fm u).lat 0).ι := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«GatBasis».«d_eq» := P2M_Formalism_BasicNotions_Examples__NZ_GatBasis_d_eq_728d917d38a8
