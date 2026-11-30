-- Prove2me | Theorems.hex_1b.hex_35.Thm_GlobalTheory_SnMass_RootUniq_conc_conj
-- name    : GlobalTheory.SnMass.RootUniq.conc_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:01:37.744131+00:00
-- url     : https://prove2.me/theorems/1b35b58b-a41c-55fb-a0ea-6b7ad5db3538
-- title:
--   Root Uniq: conc conj
-- statement:
--   The Root Uniq construction uses the conc conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L481-L485
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L481-L485

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}

theorem GlobalTheory.SnMass.RootUniq.conc_conj {P Q g : Mat k r} (hP : P ∈ Nset k r) (hQ : Q ∈ Nset k r) {μ : Measure (Mt k r)}
    (h0 : μ {x | Matrix.of x ∉ Rset k r g} = 0) :
    (μ.map (lr P⁻¹ P)) {x | Matrix.of x ∉ Rset k r (Q * g * P)} = 0 := by sorry
