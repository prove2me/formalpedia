-- Prove2me | Theorems.hex_42.hex_e5.Thm_UpperTheory_Reformulated_B_ExistsNatMultipleBasisVectorMemLattice_exists_dL
-- name    : UpperTheory.Reformulated.B.ExistsNatMultipleBasisVectorMemLattice.exists_dL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:28:38.354569+00:00
-- url     : https://prove2.me/theorems/42e54f6f-11ee-5de2-8576-3e1d31d52b69
-- title:
--   Exists Nat Multiple Basis Vector Mem Lattice: exists d L
-- statement:
--   The Exists Nat Multiple Basis Vector Mem Lattice construction uses the exists d L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsDifferentialLattice.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsDifferentialLattice.lean#L18-L31

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsDifferentialLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ExistsNatMultipleBasisVectorMemLattice.exists_dL :
    ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D),
    ∃ (dL : ℕ),
      (0 : ℕ) < dL ∧
        ∀ (i : Fin X.B.I.n),
          (↑dL : X.B.I.E) • Pi.single i (1 : X.B.I.E) ∈
            X.B.I.L := by sorry
