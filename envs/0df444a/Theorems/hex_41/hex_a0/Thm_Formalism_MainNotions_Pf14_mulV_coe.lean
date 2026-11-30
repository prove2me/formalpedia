-- Prove2me | Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
-- name    : Formalism.MainNotions.Pf14.mulV_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:55:28.129938+00:00
-- url     : https://prove2.me/theorems/41a052dd-ecc2-4397-b3a3-b1ac2383b8ae
-- title:
--   Pf14: mul V coe
-- statement:
--   The Pf14 construction uses the mul V coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeMulOfWeightSum.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeMulOfWeightSum.lean#L89-L91

import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_2b.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeLatticeMulOfWeightSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.Pf14.mulV_coe {Kf : Type*} [Field Kf] {n' m : ℕ} {lam mu nu : Fin n' → Fin (m + 1) → ℤ}
    (hnu : nu = lam + mu) (h1 : IsDominant lam) (h2 : IsDominant mu) (x : Vsp Kf lam) (y : Vsp Kf mu) :
    ((mulV hnu h1 h2 x y : Vsp Kf nu) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = x * y := by sorry

attribute [defeq] Formalism.MainNotions.Pf14.mulV_coe
