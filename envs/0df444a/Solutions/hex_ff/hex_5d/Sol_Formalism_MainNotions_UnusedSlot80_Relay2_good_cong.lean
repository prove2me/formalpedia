-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.good_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:58:50.892598+00:00
-- url     : https://prove2.me/submissions/84c8c01f-2c0b-413c-b458-f513fa66ff3b

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_8d.hex_2f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_add
import Theorems.hex_e9.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_sub
import Theorems.hex_f0.hex_f8.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_lsmul_0f8d8355434d
import Theorems.hex_f7.hex_97.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lin_gcong
import Theorems.hex_ab.hex_ab.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_lA_pow_smul
import Theorems.hex_a8.hex_f3.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_solOK_scale
import Theorems.hex_ab.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_solOK_cong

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
theorem _root_.solution (T : LocLat G Qp LL O) (hC : Ctx W T) (c : ZMod n) (j y M σ : ℕ)
    (hM : y ≤ (PD.p - 1) * M) {w τ τ' : W.DD T}
    (h : Good W T c j y M σ w τ) (h' : Good W T c j y M σ w τ') :
    ∃ N, Formalism.MainNotions.ArcLiftingSetup.InFP W T c j (Formalism.MainNotions.LiftingTheory.JJ W j y M) (Formalism.MainNotions.ArcLiftingSetup.lA W ^ N • (τ - τ')) := by
  obtain ⟨κ₁, κ₁', S₁, hS₁, hX₁⟩ := h
  obtain ⟨κ₂, κ₂', S₂, hS₂, hX₂⟩ := h'
  have a₁ := solOK_scale W T c M κ₂ hS₁
  have a₂ := solOK_scale W T c M κ₁ hS₂
  rw [add_comm κ₂ κ₁] at a₂
  obtain ⟨K, hK⟩ := solOK_cong W T hC c j y M hM a₁ a₂
  refine ⟨K + κ₁' + κ₂' + κ₁ + κ₂, ?_⟩
  have := inMultiple_sub W T c j _
    (inMultiple_add W T c j _ (inMultiple_lA_pow_smul W T c j _ (K + κ₂' + κ₂) hX₁)
      (inMultiple_lA_pow_smul W T c j _ (κ₁' + κ₂' + σ) hK))
    (inMultiple_lA_pow_smul W T c j _ (K + κ₁' + κ₁) hX₂)
  convert this using 1
  rw [φpow_lsmul, φpow_lsmul]
  exact lin_gcong _ _ _ _ _ _ _ _ _ _ _
end Formalism.MainNotions.UnusedSlot80.Relay2
