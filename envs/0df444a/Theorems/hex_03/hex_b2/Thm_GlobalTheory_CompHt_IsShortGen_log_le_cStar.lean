-- Prove2me | Theorems.hex_03.hex_b2.Thm_GlobalTheory_CompHt_IsShortGen_log_le_cStar
-- name    : GlobalTheory.CompHt.IsShortGen.log_le_cStar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:26:08.766618+00:00
-- url     : https://prove2.me/theorems/03b2db15-4e90-56b7-8f5e-11b5a762915f
-- title:
--   Is Short Gen: log le c Star
-- statement:
--   The Is Short Gen construction uses the log le c Star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHomogeneousCompIdeal.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHomogeneousCompIdeal.lean#L89-L93

import Mathlib
import Definitions.hex_7e.hex_c8.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveComp
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_b3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenFrExAndGenFromTest
import Definitions.hex_23.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EqualVolumeMeanCorrection
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Theorems.hex_ba.hex_09.Thm_GlobalTheory_CompHt_log_le_cStar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHt
open MvPolynomial NumberField IsDedekindDomain Module Filter GlobalTheory.ChowHt GlobalTheory.AllWt
open scoped ENNReal
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
omit [NumberField K] [Module K V]

theorem GlobalTheory.CompHt.IsShortGen.log_le_cStar {κ : Type} {Nm : κ → V → ℝ} {L : Submodule (𝓞 K) V} {n : ℕ} {w : Fin n → V} {abelian₂ : ℝ}
    (h : IsShortGen Nm L w abelian₂) (hL : L ≠ ⊥) : 0 ≤ Real.log abelian₂ ∧ Real.log abelian₂ ≤ cStar n abelian₂ := by sorry
