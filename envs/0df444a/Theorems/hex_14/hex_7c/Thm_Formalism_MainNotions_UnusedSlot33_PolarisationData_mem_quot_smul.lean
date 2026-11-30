-- Prove2me | Theorems.hex_14.hex_7c.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_mem_quot_smul
-- name    : Formalism.MainNotions.UnusedSlot33.PolarisationData.mem_quot_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:51:07.153892+00:00
-- url     : https://prove2.me/theorems/147ca895-37e2-5734-92c3-9fce1718d340
-- title:
--   Polarisation Data: mem quot smul
-- statement:
--   The Polarisation Data construction uses the mem quot smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaOneEightOfDifferent.lean#L72-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/LemmaOneEightOfDifferent.lean#L72-L93

import Mathlib
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Definitions.hex_39.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfPolarisation
import Definitions.hex_48.hex_61.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices Formalism.FrobeniusOrbits.OrdUnimod
open Formalism.MainNotions.UnusedSlot33.PolarisationData
variable (D : D7)
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E

theorem Formalism.MainNotions.UnusedSlot33.PolarisationData.mem_quot_smul (σ : D.host.E ≃ₐ[ℚ] D.host.E) (A Bd : Ideal (𝓞 D.host.E)) (hB : Bd ≠ ⊥)
    (x : D.host.E) :
    σ x ∈ ((σ • A : Ideal (𝓞 D.host.E)) : FI) * ((σ • Bd : Ideal (𝓞 D.host.E)) : FI)⁻¹ ↔
      x ∈ (A : FI) * (Bd : FI)⁻¹ := by sorry
