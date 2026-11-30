-- Prove2me | Theorems.hex_40.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_Loss_Marg_phi_inj
-- name    : Formalism.L2.GlobalTheoryTheory.Loss.Marg.phi_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:28:00.574792+00:00
-- url     : https://prove2.me/theorems/40dc98f5-e9c8-596c-929d-88525a93677b
-- title:
--   Marg: phi inj
-- statement:
--   The Marg construction uses the phi inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1685-L1688
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PowFourLtCeilThresholdPrime.lean#L1685-L1688

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss Formalism.L2.GlobalTheoryTheory.Loss.Marg
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.L2.GlobalTheoryTheory.Loss.Marg.phi_inj (p : ℕ) (t0 : HH D) : Function.Injective (phi D p t0) := by sorry
