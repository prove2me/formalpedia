-- Prove2me | Theorems.hex_2d.hex_4e.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_used
-- name    : Formalism.MainNotions.LemmaBAlt.ZZ_used
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:26:05.962715+00:00
-- url     : https://prove2.me/theorems/2d4e051e-3cea-4e1d-bcc3-14406ec0355b
-- title:
--   Lemma BAlt: ZZ used
-- statement:
--   The Lemma BAlt construction uses the ZZ used property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean#L45-L53

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R : Type*} [CommRing R] {N k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.ZZ_used (p : ℕ) (x : Fin N → Fin k → R) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (s : ℤ)
    (j : ℕ) (h : j < N) (hu : colH (mu ⟨j, by omega⟩) c ≠ colH (mu ⟨j + 1, by omega⟩) c) :
    ZZ p x pos mu c (j + 1) s = powC (p ^ (s - pos ⟨j, h⟩).toNat)
      (colStep c (colH (mu ⟨j, by omega⟩) c) (colH (mu ⟨j + 1, by omega⟩) c) (x ⟨j, h⟩)
        (ZZ p x pos mu c j (pos ⟨j, h⟩))) := by sorry
