-- Prove2me | solution 1 for Formalism.L2.twInRec_ok_iff_fullRk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:38:27.966427+00:00
-- url     : https://prove2.me/submissions/923bf259-95fc-4ed6-a07d-ec13396896f3

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_72.hex_72.Thm_Formalism_L2_twInOf_ok_iff_fullRk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}
variable (D : D7)
namespace Formalism.L2
theorem _root_.solution (T : ThData D) (h7 : IntegralHeckeForms.adm7 D (twEOf T)) (N0 : D.ntw.Tw → ℕ) (i : D.ntw.Tw)
    (hi : D.ntw.NonzeroIndexPlace i) :
    (twInRec D T N0).Ok i ↔ ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool,
      IntegralHeckeForms.FullRk D.nexp (twEOf T) i j b (IntegralHeckeForms.SgJ D.nexp (twEOf T) i j b) := twInOf_ok_iff_fullRk D (twEOf T) h7 N0 i hi
end Formalism.L2
