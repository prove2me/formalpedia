-- Prove2me | Theorems.hex_1c.hex_48.Thm_UpperTheory_V_Weyl_preSub
-- name    : UpperTheory.V.Weyl.preSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:19:51.707307+00:00
-- url     : https://prove2.me/theorems/1c485784-5d04-44e7-83ed-8234b8ee6ab2
-- title:
--   Weyl: pre Sub
-- statement:
--   The Weyl construction uses the pre Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylAlgebraQuantumDet/PreSub.lean#L6-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylAlgebraQuantumDet/PreSub.lean#L6-L36

import Definitions.hex_d2.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_IsTop
import Definitions.hex_09.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_SubMat
import Definitions.hex_5a.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_Curve
import Definitions.hex_8f.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_PreSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Weyl

theorem UpperTheory.V.Weyl.preSub :
    ∀ (n : ℕ) (Ξ : Pre n) (S : Submodule ℂ (Fin Ξ.d → ℂ)), (∀ y, ∀ v ∈ S, Ξ.mat y *ᵥ v ∈ S) →
      ∃ (Ξ' : Pre n) (A : Matrix (Fin Ξ.d) (Fin Ξ'.d) ℂ) (B : Matrix (Fin Ξ'.d) (Fin Ξ.d) ℂ),
        Ξ'.d = Module.finrank ℂ S ∧ B * A = 1 ∧ (∀ w, A *ᵥ w ∈ S) ∧ ∀ X, Ξ.D X * A = A * Ξ'.D X := by sorry
