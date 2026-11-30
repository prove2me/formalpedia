-- Prove2me | Theorems.hex_25.hex_44.Thm_GlobalTheory_MinorShiftJet_jetAt0_sum_left
-- name    : GlobalTheory.MinorShiftJet.jetAt0_sum_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:32:19.102398+00:00
-- url     : https://prove2.me/theorems/254492fa-a1c1-58ab-82d1-3a462fc2c944
-- title:
--   Minor Shift Jet: jet At0 sum left
-- statement:
--   The Minor Shift Jet construction uses the jet At0 sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L184-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L184-L189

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

theorem GlobalTheory.MinorShiftJet.jetAt0_sum_left {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ K) (G : MvPowerSeries σ K) :
    jetAt0 (∑ i ∈ s, P i) G = ∑ i ∈ s, jetAt0 (P i) G := by sorry
