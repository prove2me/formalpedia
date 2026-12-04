-- Prove2me | Theorems.hex_19.hex_64.Thm_GlobalTheory_JSW_Orbit_isClopen_orbit
-- name    : GlobalTheory.JSW.Orbit.isClopen_orbit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:39.72197+00:00
-- url     : https://prove2.me/theorems/1964a1a8-2523-5858-856e-f9359b54f550
-- title:
--   Orbit: is Clopen orbit
-- statement:
--   The Orbit construction uses the is Clopen orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenRowVectorOrbitCompactOpenGL.lean#L10-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenRowVectorOrbitCompactOpenGL.lean#L10-L60

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_f0.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenRowVectorOrbitCompactOpenGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Orbit

theorem GlobalTheory.JSW.Orbit.isClopen_orbit : ∀ {F : Type} [NormedField F] {n : ℕ} (B : Subgroup (GL (Fin n) F)),
    IsCompact (B : Set (GL (Fin n) F)) → IsOpen (B : Set (GL (Fin n) F)) → ∀ r₀ : Fin n → F, r₀ ≠ 0 →
    IsClopen {r : Fin n → F | ∃ b ∈ B, r = r₀ ᵥ* (b : Matrix (Fin n) (Fin n) F)} := by sorry
