-- Prove2me | solution 1 for GlobalTheory.DenSumPf.toricBetaDenominatorBound_div_twelve_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:34:00.966695+00:00
-- url     : https://prove2.me/submissions/d4fc00c8-7fd6-4642-a612-f080f0954e06

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_c5.hex_2a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunDen
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_e2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearCombinationLogBoundRealInequality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (betaBound_vp cE_vp n_vp c_vp a0 delta_vp IsClassZetaVals)
open GlobalTheory GlobalTheory.DenSumPf
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
namespace GlobalTheory.DenSumPf
theorem _root_.solution (d s : ℕ) (κ : I → ℕ) (𝔣 : Ideal (GlobalTheory.CMVal.OF E)) (z : ClassGroup (GlobalTheory.CMVal.OF E) → ℚ) (l : ℕ) :
    betaBound_vp d s κ 𝔣 z l / 12 = ((cE_vp l z + Formalism.PairingDivisionLocalBalance.wtM (2 * s) κ * a0 𝔣 l : ℕ) : ℝ) + n_vp d s κ 𝔣 l := by
  unfold betaBound_vp; push_cast; ring
end GlobalTheory.DenSumPf
