-- Prove2me | Theorems.hex_2d.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_act_smulS_75f9984bb904
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_act_smulS_75f9984bb904
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:59:01.250167+00:00
-- url     : https://prove2.me/theorems/2d2dea63-292f-4fa5-adc0-06c761e63069
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul act smul S 75f9984bb904: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul act smul S 75f9984bb904
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul act smul S 75f9984bb904 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul act smul S 75f9984bb904 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L29-L31

import Mathlib
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_c5.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {W : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_act_smulS_75f9984bb904 (hW : W ≤ Module.annihilator (MRingOver S ι) M) (c : S) (a : MRingOver S ι ⧸ W) (m : M) :
    act hW (c • a) m = c • act hW a m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearMul».«act_smulS» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_act_smulS_75f9984bb904
