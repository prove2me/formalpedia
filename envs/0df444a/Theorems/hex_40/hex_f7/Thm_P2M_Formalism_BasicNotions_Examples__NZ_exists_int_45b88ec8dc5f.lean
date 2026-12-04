-- Prove2me | Theorems.hex_40.hex_f7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_exists_int_45b88ec8dc5f
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_exists_int_45b88ec8dc5f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:02:19.95704+00:00
-- url     : https://prove2.me/theorems/40f7da57-ab99-5137-8769-058aa0c1686d
-- title:
--   P2 M Formalism Basic Notions Examples  NZ exists int 45b88ec8dc5f: P2 M Formalism Basic Notions Examples  NZ exists int 45b88ec8dc5f
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ exists int 45b88ec8dc5f construction uses the P2 M Formalism Basic Notions Examples  NZ exists int 45b88ec8dc5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L44-L48

import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Definitions.hex_55.hex_9d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EMjNApply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (E : EmbC D C)
variable (M : HLat D.what₂.LL) (w : D.what₂.places.Pl) (j : ℕ) (eI : I.ix j → M.ι)

theorem P2M_Formalism_BasicNotions_Examples__NZ_exists_int_45b88ec8dc5f (c : 𝓞 D.what₂.LL) : ∃ r : C.Ok (E.twI w) 1,
    E.embW w (c : D.what₂.LL) = algebraMap (C.Ok (E.twI w) 1) (FractionRing (C.Ok (E.twI w) 1)) r := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«exists_int» := P2M_Formalism_BasicNotions_Examples__NZ_exists_int_45b88ec8dc5f
