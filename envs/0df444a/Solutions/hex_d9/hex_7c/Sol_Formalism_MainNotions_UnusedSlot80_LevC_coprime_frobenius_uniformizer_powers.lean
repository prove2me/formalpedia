-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevC.coprime_frobenius_uniformizer_powers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:47:19.740128+00:00
-- url     : https://prove2.me/submissions/5526ff53-c395-4a8e-93ec-2aa0879c7a58

import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_62.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoprimeFrobeniusUniformizerPowers
import Theorems.hex_54.hex_9e.Thm_Formalism_MainNotions_UnusedSlot80_LevC_ps_zero
import Theorems.hex_ec.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_pS_sub
import Theorems.hex_8c.hex_1c.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR__pow_A__581aa4b9031b
import Theorems.hex_68.hex_f5.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR__pow_qP_0b1195e35a52
import Theorems.hex_28.hex_ed.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_cancel_A__d7c9d5354d52
import Theorems.hex_f6.hex_82.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_qP_A__01e9dc1c5a58
import Theorems.hex_73.hex_34.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_q_component_ne_zero__68adcb424936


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevC
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hp0 : ((PD.p : ℕ) : O) ≠ 0) (s : ℕ) (hs : 1 ≤ s) :
    Cop W (Formalism.MainNotions.ArcLiftingSetup.ps W s) (Formalism.MainNotions.ArcLiftingSetup.ps W 0) := by
  obtain ⟨a, ha⟩ := Formalism.MainNotions.UnusedSlot80.ToolsR.φpow_qP hR s hs
  have hq : Formalism.MainNotions.WachCoordinates.qP W = Formalism.MainNotions.ArcLiftingSetup.ps W 0 := by
    rw [ps_zero]; rfl
  have haΔ : a ∈ W.AΔ := by
    refine Formalism.MainNotions.UnusedSlot80.ToolsR.cancel_AΔ (Formalism.MainNotions.UnusedSlot80.ToolsR.qP_AΔ hR)
      (Formalism.MainNotions.UnusedSlot80.ToolsR.q_component_ne_zero' hR hp0) ?_
    rw [← ha]; exact Formalism.MainNotions.UnusedSlot80.ToolsR.φpow_AΔ s hR.1
  have e1 : Formalism.MainNotions.ArcLiftingSetup.ps W s - Formalism.MainNotions.ArcLiftingSetup.lA W = (W.φA ^ s) W.π₀ :=
    Formalism.MainNotions.UnusedSlot80.ToolsR.pS_sub s
  refine ⟨1, 1, W.AΔ.one_mem, -a, W.AΔ.neg_mem haΔ, ?_⟩
  rw [hq] at ha
  linear_combination (-1 : LetA O n) * e1 - ha
end Formalism.MainNotions.UnusedSlot80.LevC
