-- Prove2me | Theorems.hex_1f.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Eq_SqG_eqP_outright
-- name    : Formalism.L2.PairingIndexBounds.Eq.SqG.eqP_outright
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:41:26.111922+00:00
-- url     : https://prove2.me/theorems/1fcf51a2-9dc7-52b4-bdc4-6f63946f5546
-- title:
--   Sq G: eq P outright
-- statement:
--   The Sq G construction uses the eq P outright property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/Outright.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/Outright.lean#L6-L9

import Definitions.hex_52.hex_2b.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_EqPAll
import Definitions.hex_3f.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitPairGen
import Definitions.hex_72.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_Outright
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.SqG

theorem Formalism.L2.PairingIndexBounds.Eq.SqG.eqP_outright {D : Formalism.BasicNotions.D7} {cc : Ideal (NumberField.RingOfIntegers D.host.K)} {δ : ℂ}
    (B : Formalism.L2.Ker.Base D cc δ) (hcc : Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc) (hδ : Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    (hS : B.StdOK) (χ : Formalism.MainNotions.TaylorLogMetric.IdE D → ℂ) (hχ : Formalism.MainNotions.TaylorLogMetric.IsChi D χ) : B.EqP χ := by sorry
