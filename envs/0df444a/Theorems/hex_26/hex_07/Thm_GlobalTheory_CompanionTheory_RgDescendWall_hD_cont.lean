-- Prove2me | Theorems.hex_26.hex_07.Thm_GlobalTheory_CompanionTheory_RgDescendWall_hD_cont
-- name    : GlobalTheory.CompanionTheory.RgDescendWall.hD_cont
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:05:10.421429+00:00
-- url     : https://prove2.me/theorems/2607e139-4be9-5519-8a41-db02b5beba56
-- title:
--   Rg Descend Wall: h D cont
-- statement:
--   The Rg Descend Wall construction uses the h D cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsParComap.lean#L197-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsParComap.lean#L197-L231

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_CompanionTheory_RgTransfer_cj_apply
import Theorems.hex_b1.hex_e7.Thm_GlobalTheory_CompanionTheory_RgTransfer_ht_left
import Theorems.hex_21.hex_b0.Thm_GlobalTheory_CompanionTheory_RgTransfer_leftGood_comp
import Theorems.hex_2a.hex_4a.Thm_GlobalTheory_CompanionTheory_RgTransfer_sec_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory.CompanionTheory.RgTransfer (cj cj_apply leftGood_comp sec_left Law ht_left)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDescendWall
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G₁ : Type} [Group G₁] [TopologicalSpace G₁]
variable {Γ K P : Subgroup G} {Γ₁ K₁ : Subgroup G₁} {j : G₁ →* G} {c : G → ℂ}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

theorem GlobalTheory.CompanionTheory.RgDescendWall.hD_cont [IsTopologicalGroup G] {T : Type} [TopologicalSpace T] (hK : IsCompact (K : Set G))
    (hcl : IsClosed (P : Set G)) (hi : Iwa P K) {ρ : K →* (W →L[ℂ] W)} (hρ : Continuous ρ)
    {s : P → G₁} (hsc : Continuous s) (hs : ∀ p, j (s p) = p) {F : T → G₁ → A →L[ℂ] W}
    (hF : ∀ t, Equi j ρ (F t)) (hc : Continuous fun y : T × G₁ => F y.1 y.2) :
    Continuous fun y : T × G => hD hi ρ s (F y.1) y.2 := by sorry
