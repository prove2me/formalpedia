-- Prove2me | Theorems.hex_2d.hex_3b.Thm_P2M_Formalism_BasicNotions_Examples__NZ_nchN_tie_a13d9db149fc
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_nchN_tie_a13d9db149fc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:48.514921+00:00
-- url     : https://prove2.me/theorems/2d3b939b-f709-566e-95a2-1c08ea75449a
-- title:
--   P2 M Formalism Basic Notions Examples  NZ nch N tie a13d9db149fc: P2 M Formalism Basic Notions Examples  NZ nch N tie a13d9db149fc
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ nch N tie a13d9db149fc construction uses the P2 M Formalism Basic Notions Examples  NZ nch N tie a13d9db149fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EmbeddingBaseFieldCondition.lean#L117-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EmbeddingBaseFieldCondition.lean#L117-L123

import Definitions.hex_90.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RangeInclEqSpan
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_42.hex_a8.Def_Formalism_SharpRestriction_InertJacobiLevels_ResCharConj
import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
variable (E : EmbC D C)
variable (S : StdMt D C I)
set_option synthInstance.maxHeartbeats 400000

theorem P2M_Formalism_BasicNotions_Examples__NZ_nchN_tie_a13d9db149fc : NChTie (recN D C I he) (nchN D C I he E S) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«nchN_tie» := P2M_Formalism_BasicNotions_Examples__NZ_nchN_tie_a13d9db149fc
