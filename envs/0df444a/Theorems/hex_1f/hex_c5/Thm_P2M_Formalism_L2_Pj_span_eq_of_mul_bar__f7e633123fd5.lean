-- Prove2me | Theorems.hex_1f.hex_c5.Thm_P2M_Formalism_L2_Pj_span_eq_of_mul_bar__f7e633123fd5
-- name    : P2M_Formalism_L2_Pj_span_eq_of_mul_bar__f7e633123fd5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:03:07.327978+00:00
-- url     : https://prove2.me/theorems/1fc5e5f8-0de8-4a46-a000-4e41b1aac213
-- title:
--   P2 M Formalism L2 Pj span eq of mul bar  f7e633123fd5: P2 M Formalism L2 Pj span eq of mul bar  f7e633123fd5
-- statement:
--   The P2 M Formalism L2 Pj span eq of mul bar  f7e633123fd5 construction uses the P2 M Formalism L2 Pj span eq of mul bar  f7e633123fd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L73-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L73-L81

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {R : Type} [CommRing R] [IsDedekindDomain R]

theorem P2M_Formalism_L2_Pj_span_eq_of_mul_bar__f7e633123fd5 (bar : R ≃+* R) {I₀ I₁ : Ideal R} {g₀ g₁ a : R} (hg : g₀ * g₁ ≠ 0)
    (hprod : (I₀ * I₁) * (I₀ * I₁).map (bar : R →+* R) = Ideal.span {g₀ * g₁})
    (hcop : (I₀ * I₁) ⊔ (I₀ * I₁).map (bar : R →+* R) = ⊤)
    (hg₀ : g₀ ∈ I₀) (hg₁ : g₁ ∈ I₁) (hb₀ : bar g₀ = g₀) (hb₁ : bar g₁ = g₁)
    (ha : a ∈ I₁) (hn : a * bar a = g₁) : Ideal.span {a} = I₁ := by sorry

alias «Formalism».«L2».«Pj».«span_eq_of_mul_bar'» := P2M_Formalism_L2_Pj_span_eq_of_mul_bar__f7e633123fd5
