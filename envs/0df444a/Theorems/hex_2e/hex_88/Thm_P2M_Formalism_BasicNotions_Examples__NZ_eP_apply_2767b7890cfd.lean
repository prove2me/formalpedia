-- Prove2me | Theorems.hex_2e.hex_88.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eP_apply_2767b7890cfd
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eP_apply_2767b7890cfd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:31:30.897993+00:00
-- url     : https://prove2.me/theorems/2e8824eb-13f9-54d7-8a3b-d8e20235af1a
-- title:
--   P2 M Formalism Basic Notions Examples  NZ e P apply 2767b7890cfd: P2 M Formalism Basic Notions Examples  NZ e P apply 2767b7890cfd
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ e P apply 2767b7890cfd construction uses the P2 M Formalism Basic Notions Examples  NZ e P apply 2767b7890cfd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L75-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowQ.lean#L75-L75

import Definitions.hex_fb.hex_54.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowP
import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)

theorem P2M_Formalism_BasicNotions_Examples__NZ_eP_apply_2767b7890cfd (x : En a) (i : Fin a) : eP a n1 x i = if (i : ℕ) < n1 then x i else 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eP_apply» := P2M_Formalism_BasicNotions_Examples__NZ_eP_apply_2767b7890cfd
