-- Prove2me | Theorems.hex_20.hex_f8.Thm_P2M_GlobalTheory_CokerL_isoProj_mem_isotypic__ed6ac22b61ae
-- name    : P2M_GlobalTheory_CokerL_isoProj_mem_isotypic__ed6ac22b61ae
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:56:03.963913+00:00
-- url     : https://prove2.me/theorems/20f8f428-8ed5-5bc4-bf03-c915a9cdc672
-- title:
--   P2 M Global Theory Coker L iso Proj mem isotypic  ed6ac22b61ae: P2 M Global Theory Coker L iso Proj mem isotypic  ed6ac22b61ae
-- statement:
--   The P2 M Global Theory Coker L iso Proj mem isotypic  ed6ac22b61ae construction uses the P2 M Global Theory Coker L iso Proj mem isotypic  ed6ac22b61ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsotypicProjectorMemIsotypicPartExplicit.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsotypicProjectorMemIsotypicPartExplicit.lean#L45-L49

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemIsotypicPartExplicit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CokerL
open PowerSeries GlobalTheory.BK
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]

theorem P2M_GlobalTheory_CokerL_isoProj_mem_isotypic__ed6ac22b61ae : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K]
    [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime]
    [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (P : PhiMod O K l e a ι)
    (Δ : Descent P) (c : ZMod e) (v : Vec K a ι), GlobalTheory.CokerL.isoProj Δ c v ∈ Δ.isotypic c := by sorry

alias «GlobalTheory».«CokerL».«isoProj_mem_isotypic'» := P2M_GlobalTheory_CokerL_isoProj_mem_isotypic__ed6ac22b61ae
