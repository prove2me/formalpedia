-- Prove2me | Theorems.hex_10.hex_13.Thm_GlobalTheory_PhiGam_Close_key
-- name    : GlobalTheory.PhiGam.Close.key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:57:17.007866+00:00
-- url     : https://prove2.me/theorems/1013f031-81e9-4cbc-bdb1-a71ee2a8865a
-- title:
--   Close: key
-- statement:
--   The Close construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CloseVectorNeZero.lean#L144-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CloseVectorNeZero.lean#L144-L261

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]

theorem GlobalTheory.PhiGam.Close.key {l : ℕ} (hl : 0 < l)
    (R : _root_.GlobalTheory.PhiGam.RingPG k l) [FiniteDimensional k⸨X⸩ V] (f : V →ₗ[k] V)
    (hf : _root_.GlobalTheory.PhiGam.Semi R.φ f)
    (het : Submodule.span k⸨X⸩ (Set.range f) = ⊤) (N : Submodule k⟦X⟧ V)
    (hN : _root_.GlobalTheory.PhiGam.IsLat N) (m : ℕ) (x : V)
    (h : _root_.GlobalTheory.PhiGam.vv k ^ m • f x ∈ _root_.GlobalTheory.PhiGam.pull f N) :
    _root_.GlobalTheory.PhiGam.vv k ^ (m / l) • x ∈ N := by sorry
