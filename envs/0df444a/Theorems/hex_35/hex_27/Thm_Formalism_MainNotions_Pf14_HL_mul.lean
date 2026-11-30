-- Prove2me | Theorems.hex_35.hex_27.Thm_Formalism_MainNotions_Pf14_HL_mul
-- name    : Formalism.MainNotions.Pf14.HL_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:56:27.020117+00:00
-- url     : https://prove2.me/theorems/352705ce-ada9-520f-bdbe-6a58baa995c2
-- title:
--   Pf14: HL mul
-- statement:
--   The Pf14 construction uses the HL mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeMulOfWeightSum.lean#L134-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/EdgeLatticeMulOfWeightSum.lean#L134-L142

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
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]

theorem Formalism.MainNotions.Pf14.HL_mul (D : Formalism.BasicNotions.D7) (hM : tableLineDegreeFive.LevelPrimesProviso D) (ι : Qq →+* Kf) (σ : Qq ≃+* Qq)
    {lam mu nu : Fin n' → Fin (m + 1) → ℤ} (hnu : nu = lam + mu)
    (h1 : IsDominant lam) (h2 : IsDominant mu) (L : Submodule W (Fin (m + 1) → Qq)) (c : Kf) (hc : c ≠ 0) (a b : ℤ)
    {x : Vsp Kf lam} {y : Vsp Kf mu} {z : Vsp Kf nu}
    (hz : (z : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = x * y)
    (hx : x ∈ scale (c ^ a) (HL (O := O) ι σ lam L)) (hy : y ∈ scale (c ^ b) (HL (O := O) ι σ mu L)) :
    z ∈ scale (c ^ (a + b)) (HL (O := O) ι σ nu L) := by sorry
