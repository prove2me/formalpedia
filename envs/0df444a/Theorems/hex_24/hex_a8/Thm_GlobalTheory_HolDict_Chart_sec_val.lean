-- Prove2me | Theorems.hex_24.hex_a8.Thm_GlobalTheory_HolDict_Chart_sec_val
-- name    : GlobalTheory.HolDict.Chart.sec_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:17:21.335824+00:00
-- url     : https://prove2.me/theorems/24a80f7a-e775-55d9-8f69-28754192949a
-- title:
--   Chart: sec val
-- statement:
--   The Chart construction uses the sec val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjInvol.lean#L46-L47

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_92.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpData
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_48.hex_d0.Thm_Formalism_DivisionValues_W5_anti
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HolDict GlobalTheory.SmoothForms NormedSpace
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Chart
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] (σ : 𝔸 →ₗ[ℝ] 𝔸)
variable {σ} (anti : ∀ a b, σ (a * b) = σ b * σ a) (one : σ 1 = 1) (invol : ∀ a, σ (σ a) = a)

theorem GlobalTheory.HolDict.Chart.sec_val {a : 𝔸} (h : σ a * a = 1) : ((sec σ anti one invol a : 𝔸ˣ) : 𝔸) = a := by sorry
