-- Prove2me | Theorems.hex_32.hex_f8.Thm_P2M_Formalism_BasicNotions_Examples__exists_emb_a48223395d4c
-- name    : P2M_Formalism_BasicNotions_Examples__exists_emb_a48223395d4c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:45.937604+00:00
-- url     : https://prove2.me/theorems/32f8d401-e874-5f4e-98f5-e675d4c3e689
-- title:
--   P2 M Formalism Basic Notions Examples  exists emb a48223395d4c: P2 M Formalism Basic Notions Examples  exists emb a48223395d4c
-- statement:
--   The P2 M Formalism Basic Notions Examples  exists emb a48223395d4c construction uses the P2 M Formalism Basic Notions Examples  exists emb a48223395d4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L158-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/LocAtB.lean#L158-L219

import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e0.hex_ad.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtA
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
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
open NumberField IsDedekindDomain HeightOneSpectrum WithZero ValuativeRel Formalism.MainNotions.S.Loc
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (sig : E →ₐ[F] E) (hsig : ∀ x, sig (sig x) = x) (h2 : Module.finrank F E = 2)
  (v : HeightOneSpectrum (𝓞 F))
include hsig

theorem P2M_Formalism_BasicNotions_Examples__exists_emb_a48223395d4c {K : Type} [Field K] [Algebra F K]
    (hfix : ∀ x, sig x = x → ∃ a, algebraMap F E a = x) (b : E) (hb0 : b ≠ 0) (hb : sig b = -b)
    (d : ℕ) (hb2 : b ^ 2 = -(d : E)) (r : K) (hr : r ^ 2 = -(d : K)) : Nonempty (E →ₐ[F] K) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«exists_emb» := P2M_Formalism_BasicNotions_Examples__exists_emb_a48223395d4c
