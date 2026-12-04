-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.good_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:38:02.35316+00:00
-- url     : https://prove2.me/submissions/ad138ee6-340a-4713-9054-33a13db8db42

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_8d.hex_2f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_add
import Theorems.hex_f0.hex_f8.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_lsmul_0f8d8355434d
import Theorems.hex_4a.hex_cf.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lin_gadd
import Theorems.hex_ab.hex_ab.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_lA_pow_smul
import Theorems.hex_01.hex_5e.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_solOK_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution (T : LocLat G Qp LL O) (c : ZMod n) (j y M σ : ℕ) {w₁ w₂ τ₁ τ₂ : W.DD T}
    (h₁ : Good W T c j y M σ w₁ τ₁) (h₂ : Good W T c j y M σ w₂ τ₂) :
    Good W T c j y M σ (w₁ + w₂) (τ₁ + τ₂) := by
  obtain ⟨κ₁, κ₁', S₁, hS₁, hX₁⟩ := h₁
  obtain ⟨κ₂, κ₂', S₂, hS₂, hX₂⟩ := h₂
  have hS := solOK_add W T c M hS₁ hS₂
  have e : W.γ T (w₁ + w₂) - (w₁ + w₂) = (W.γ T w₁ - w₁) + (W.γ T w₂ - w₂) := by
    rw [map_add]; abel
  rw [← e] at hS
  refine ⟨κ₁ + κ₂, κ₁' + κ₂', _, hS, ?_⟩
  have := inMultiple_add W T c j _ (inMultiple_lA_pow_smul W T c j _ (κ₂' + κ₂) hX₁) (inMultiple_lA_pow_smul W T c j _ (κ₁' + κ₁) hX₂)
  convert this using 1
  rw [map_add, φpow_lsmul, φpow_lsmul]
  exact lin_gadd _ _ _ _ _ _ _ _ _ _
end Formalism.MainNotions.UnusedSlot80.Relay2
