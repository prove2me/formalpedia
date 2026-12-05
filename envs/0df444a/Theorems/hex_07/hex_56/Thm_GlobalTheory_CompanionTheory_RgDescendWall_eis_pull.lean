-- Prove2me | Theorems.hex_07.hex_56.Thm_GlobalTheory_CompanionTheory_RgDescendWall_eis_pull
-- name    : GlobalTheory.CompanionTheory.RgDescendWall.eis_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:04:56.9984+00:00
-- url     : https://prove2.me/theorems/075673f4-794f-591e-9a4a-c42c691df141
-- title:
--   Rg Descend Wall: eis pull
-- statement:
--   The Rg Descend Wall construction uses the eis pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsParComap.lean#L150-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsParComap.lean#L150-L160

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_CompanionTheory_RgTransfer_cj_apply
import Theorems.hex_35.hex_b5.Thm_GlobalTheory_CompanionTheory_RgTransfer_eis_pull
import Theorems.hex_b1.hex_e7.Thm_GlobalTheory_CompanionTheory_RgTransfer_ht_left
import Theorems.hex_21.hex_b0.Thm_GlobalTheory_CompanionTheory_RgTransfer_leftGood_comp
import Theorems.hex_2a.hex_4a.Thm_GlobalTheory_CompanionTheory_RgTransfer_sec_left
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law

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

theorem GlobalTheory.CompanionTheory.RgDescendWall.eis_pull (hΓ : Γ₁.map j = Γ) (hpar : IsPar Γ K P c) {ρ : K →* (W →L[ℂ] W)}
    (law : Law K P c ρ) {ρ₁ : K₁ →* (W →L[ℂ] W)} {w : W} (hw : w ∈ secSp K P c ρ)
    (hsec : ∀ x, sec K₁ (P.comap j) (c ∘ j) ρ₁ x w = sec K P c ρ (j x) w) {Λ : G → ℂ} {Λ₁ : G₁ → ℂ}
    (hΛ₁ : ∀ x, Λ₁ x = Λ (j x)) (hinv : ∀ γ ∈ Γ, γ ∈ P → ∀ x, Λ (γ * x) = Λ x) (x : G₁) :
    eis Γ₁ K₁ (P.comap j) (c ∘ j) ρ₁ Λ₁ x w = eis Γ K P c ρ Λ (j x) w := by sorry
