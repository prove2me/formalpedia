-- Prove2me | Theorems.hex_43.hex_c0.Thm_UpperTheory_V_AlgebraTools_orthonormal_local
-- name    : UpperTheory.V.AlgebraTools.orthonormal_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:25.122086+00:00
-- url     : https://prove2.me/theorems/43c04554-df8d-4d13-920a-6c714813eee8
-- title:
--   Algebra Tools: orthonormal local
-- statement:
--   The Algebra Tools construction uses the orthonormal local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/OrthonormalLocal.lean#L35-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/OrthonormalLocal.lean#L35-L76

import Mathlib
import Definitions.hex_f5.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DiagLocal
import Definitions.hex_60.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_OrthonormalLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.orthonormal_local :
    ∀ {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [HenselianLocalRing R'] (φ : R →+* R') {n : ℕ} (H : Matrix (Fin n) (Fin n) R), IsUnit (2 : R) → Hᵀ = H → IsUnit H.det → (∀ c : Rˣ, IsSquare (residue R' (φ c))) → ∃ P : GL (Fin n) R', (P : Matrix (Fin n) (Fin n) R')ᵀ * H.map φ * P = 1 := by sorry
