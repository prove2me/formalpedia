-- Prove2me | Theorems.hex_14.hex_8f.Thm_GlobalTheory_FlagModulus_mem_lower_half
-- name    : GlobalTheory.FlagModulus.mem_lower_half
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:34:42.919716+00:00
-- url     : https://prove2.me/theorems/148fbbd4-7372-5adc-8b14-69e48c39629c
-- title:
--   Flag Modulus: mem lower half
-- statement:
--   The Flag Modulus construction uses the mem lower half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagLeviConjHaarModulus.lean#L224-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagLeviConjHaarModulus.lean#L224-L249

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_b1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConjStatement
import Definitions.hex_de.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitaryStatement
import Definitions.hex_5c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankAndDetOfRealBasisSkewPartStatement
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DoubledFlagSumEqUnipotentDimAndLayerProdStatement
import Definitions.hex_09.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasisReTraceMulConjTransposeStatement
import Definitions.hex_f6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjGaugeMeasureEqInvDetSmulStatement
import Definitions.hex_06.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviConjHaarModulus
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_d1.hex_d6.Thm_GlobalTheory_GaugeSubLip_lower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
open Formalism.REAL (Jm inG UJ Jm_mul_self Jm_conjTranspose)
variable {n : ℕ} {ε : Fin n → Bool}
variable {a : ℕ}
variable {j : Fin a → ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}

theorem GlobalTheory.FlagModulus.mem_lower_half {X : Matrix (Fin n) (Fin n) ℂ} : X ∈ lower (dblFlag ε W) (a + 1) ↔
    (∀ i : Fin a, ∀ y ∈ W i.succ, X *ᵥ y ∈ W i.castSucc) ∧
      ∀ y, (∀ x ∈ W (Fin.last a), star x ⬝ᵥ (Jm ε *ᵥ y) = 0) → X *ᵥ y ∈ W (Fin.last a) := by sorry
