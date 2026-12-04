-- Prove2me | Theorems.hex_3c.hex_aa.Thm_P2M_Formalism_BasicNotions_Examples__TwB_embF_lt_iff_4c861a5bd80f
-- name    : P2M_Formalism_BasicNotions_Examples__TwB_embF_lt_iff_4c861a5bd80f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:20.410611+00:00
-- url     : https://prove2.me/theorems/3caaa977-8959-566c-b41f-b4ff637aac83
-- title:
--   P2 M Formalism Basic Notions Examples  Tw B emb F lt iff 4c861a5bd80f: P2 M Formalism Basic Notions Examples  Tw B emb F lt iff 4c861a5bd80f
-- statement:
--   The P2 M Formalism Basic Notions Examples  Tw B emb F lt iff 4c861a5bd80f construction uses the P2 M Formalism Basic Notions Examples  Tw B emb F lt iff 4c861a5bd80f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocI.lean#L57-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocI.lean#L57-L80

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_d9.hex_ce.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
import Definitions.hex_09.hex_b7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc LB
open Formalism.BasicNotions.Examples₂.TwB
variable {l : ℕ} [hl : Fact l.Prime] {F : Type} [Field F] (LL : FinExt l) (φ : F →+* PadicAlgCl l)
  (hφ : ∀ x, φ x ∈ LL.1)

theorem P2M_Formalism_BasicNotions_Examples__TwB_embF_lt_iff_4c861a5bd80f (x : F) : ‖φ x‖ < 1 ↔ ∃ y ∈ maximalIdeal ↥(OL LL),
    algebraMap ↥(OL LL) (FractionRing ↥(OL LL)) y = embF LL φ hφ x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«TwB».«embF_lt_iff» := P2M_Formalism_BasicNotions_Examples__TwB_embF_lt_iff_4c861a5bd80f
