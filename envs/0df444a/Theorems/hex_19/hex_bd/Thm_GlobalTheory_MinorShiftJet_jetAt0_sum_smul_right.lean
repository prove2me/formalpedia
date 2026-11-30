-- Prove2me | Theorems.hex_19.hex_bd.Thm_GlobalTheory_MinorShiftJet_jetAt0_sum_smul_right
-- name    : GlobalTheory.MinorShiftJet.jetAt0_sum_smul_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:08:18.340522+00:00
-- url     : https://prove2.me/theorems/19bdeb0b-7ddc-4f9d-9087-3aae17cc0f1d
-- title:
--   Minor Shift Jet: jet At0 sum smul right
-- statement:
--   The Minor Shift Jet construction uses the jet At0 sum smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L191-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L191-L197

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {k : Type} [CommRing k]
variable {K : Type} [Field K]

theorem GlobalTheory.MinorShiftJet.jetAt0_sum_smul_right {σ ι : Type} (s : Finset ι) (P : MvPolynomial σ K) (c : ι → K)
    (G : ι → MvPowerSeries σ K) :
    jetAt0 P (∑ i ∈ s, c i • G i) = ∑ i ∈ s, c i * jetAt0 P (G i) := by sorry
