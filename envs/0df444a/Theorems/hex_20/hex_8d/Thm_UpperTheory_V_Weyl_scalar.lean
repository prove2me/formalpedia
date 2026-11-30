-- Prove2me | Theorems.hex_20.hex_8d.Thm_UpperTheory_V_Weyl_scalar
-- name    : UpperTheory.V.Weyl.scalar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:10:20.601516+00:00
-- url     : https://prove2.me/theorems/208da4a6-921e-52ab-ab71-9a38a838deb1
-- title:
--   Weyl: scalar
-- statement:
--   The Weyl construction uses the scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylAlgebraQuantumDet/Scalar.lean#L12-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylAlgebraQuantumDet/Scalar.lean#L12-L64

import Definitions.hex_d2.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_IsTop
import Definitions.hex_5a.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_GlRel
import Definitions.hex_a1.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_QdetComm
import Definitions.hex_d6.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_CommAll
import Definitions.hex_25.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_TopLie
import Definitions.hex_c1.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_QdetHW
import Definitions.hex_58.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_QdetRect
import Definitions.hex_8f.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_PreSub
import Definitions.hex_6c.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_Scalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Weyl

theorem UpperTheory.V.Weyl.scalar :
    ∀ (n : ℕ) (Ξ : Pre n) (ν : Fin n → ℕ) (v : Fin Ξ.d → ℂ), v ≠ 0 → Ξ.IsTop ν v →
      ∃ Ξ' : Pre n, 0 < Ξ'.d ∧ Ξ'.d ≤ Ξ.d ∧ Ξ'.HasWt fun k => (ν k : ℂ) := by sorry
