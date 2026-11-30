-- Prove2me | Theorems.hex_40.hex_4e.Thm_GlobalTheory_BK_X_pow_smul_mem_l_pow_MM_add_FilMM
-- name    : GlobalTheory.BK.X_pow_smul_mem_l_pow_MM_add_FilMM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:07:26.290897+00:00
-- url     : https://prove2.me/theorems/404ebaaf-788a-4b25-9484-1d7276ffd5ad
-- title:
--   BK: X pow smul mem l pow MM add Fil MM
-- statement:
--   The BK construction uses the X pow smul mem l pow MM add Fil MM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XPowSmulMemPrimePowAddFiltrationPhiModule.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XPowSmulMemPrimePowAddFiltrationPhiModule.lean#L44-L56

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_24.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XPowSmulMemPrimePowAddFiltrationPhiModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e]

theorem GlobalTheory.BK.X_pow_smul_mem_l_pow_MM_add_FilMM (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
    [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime]
    [NormedAlgebra ℚ_[l] K] [NeZero e] (P : PhiMod O K l e a ι) (j : ℕ) (hj : j ≤ l)
    (w : Vec K a ι) (hw : w ∈ P.MM) : ∃ s ∈ P.MM, ∃ f ∈ P.FilMM j,
      (X : K⟦X⟧) ^ (e * l) • w = (l : K) ^ (l - j) • s + f := by sorry
