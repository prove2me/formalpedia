-- Prove2me | Theorems.hex_39.hex_f8.Thm_Formalism_MainNotions_Pf14_toV_mul
-- name    : Formalism.MainNotions.Pf14.toV_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:58:07.605338+00:00
-- url     : https://prove2.me/theorems/39f8df1b-bf5e-5ea6-b79c-073c601cf056
-- title:
--   Pf14: to V mul
-- statement:
--   The Pf14 construction uses the to V mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeMulOfWeightSum.lean#L112-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeMulOfWeightSum.lean#L112-L130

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
variable {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {n' m : ℕ}

theorem Formalism.MainNotions.Pf14.toV_mul (D : Formalism.BasicNotions.D7) (hM : tableLineDegreeFive.LevelPrimesProviso D) {lam mu nu : Fin n' → Fin (m + 1) → ℤ} (hnu : nu = lam + mu)
    (h1 : IsDominant lam) (h2 : IsDominant mu) (Λ : Fin n' → Submodule O (Fin (m + 1) → Kf)) (α β : Kf)
    {x : Vsp Kf lam} {y : Vsp Kf mu} {z : Vsp Kf nu}
    (hz : (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = x * y)
    (hx : x ∈ scale α (toV lam (Hten O lam Λ))) (hy : y ∈ scale β (toV mu (Hten O mu Λ))) :
    z ∈ scale (α * β) (toV nu (Hten O nu Λ)) := by sorry
