-- Prove2me | Theorems.hex_25.hex_a5.Thm_GlobalTheory_TypeSum_SmoothFrechet_sn_act_le
-- name    : GlobalTheory.TypeSum.SmoothFrechet.sn_act_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:17:16.421153+00:00
-- url     : https://prove2.me/theorems/25a512bd-4c84-5e20-a8d7-adfb6d16a5d6
-- title:
--   Smooth Frechet: sn act le
-- statement:
--   The Smooth Frechet construction uses the sn act le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothVectorsModerateGrowthSmoothFrechetRep.lean#L182-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothVectorsModerateGrowthSmoothFrechetRep.lean#L182-L208

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
variable {d : ℕ}
variable {b : Fin d → lie (Jm ε)} {φ : Fin d → (Mx n →ₗ[ℝ] ℝ)}

theorem GlobalTheory.TypeSum.SmoothFrechet.sn_act_le (h : ModRep ε ρ) (hb : ∀ X : lie (Jm ε), ∑ j, φ j X • b j = X) (k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (g : Mx n) (hg : g ∈ UJset ε) (v : Fam ε ρ),
      sn ρ b k (act h hg v) ≤ C * (1 + hs g) ^ N * sn ρ b k v := by sorry
