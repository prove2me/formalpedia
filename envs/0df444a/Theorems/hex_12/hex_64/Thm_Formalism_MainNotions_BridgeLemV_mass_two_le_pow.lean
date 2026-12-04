-- Prove2me | Theorems.hex_12.hex_64.Thm_Formalism_MainNotions_BridgeLemV_mass_two_le_pow
-- name    : Formalism.MainNotions.BridgeLemV.mass_two_le_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:53:08.484721+00:00
-- url     : https://prove2.me/theorems/12649a0e-3110-53f0-84c9-f43a6382e9c2
-- title:
--   Bridge Lem V: mass two le pow
-- statement:
--   The Bridge Lem V construction uses the mass two le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLemV.lean#L89-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLemV.lean#L89-L137

import Definitions.hex_fc.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVN
import Definitions.hex_8e.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemVL
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_27.hex_55.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CovolumeIntegerLatticeEq
import Definitions.hex_c9.hex_07.Def_Formalism_FlagUnipotentLattices_ArithmeticIdentityEntries
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemV
open NumberField Formalism.HermitianLatticesTheory Formalism.HermitianLattices.Ext.L3
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]

theorem Formalism.MainNotions.BridgeLemV.mass_two_le_pow (hK : IsCMUnram K) {Y : ℝ} (hY : 2 ≤ Y) (hv : 2 * vInv K ≤ Y)
    (hf : (fDeg K : ℝ) ≤ Y) :
    mass (Formalism.MainNotions.StandardLattice.stdForm K 2) (Formalism.MainNotions.StandardLattice.stdLat K 2) ≤ Y ^ (22 * fDeg K) := by sorry
