-- Prove2me | solution 1 for GlobalTheory.BesselMove.sig_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:33:36.117338+00:00
-- url     : https://prove2.me/submissions/c4691390-60c0-40ae-aeba-3f2d943f1c87

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothMapsClosure
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodular
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
import Theorems.hex_78.hex_78.Thm_P2M_GlobalTheory_BesselMove_mul_mem__49174b7e6baf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselMove
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {R : Rep k r}
namespace GlobalTheory.BesselMove
theorem _root_.solution (hR : IsURepOn (GG k r) R.σ) {c : MM k r} (hc : c ∈ GG k r) {v : R.H} (hv : v ∈ R.sm) :
    R.σ c v ∈ R.sm := by
  intro g₀ hg₀
  obtain ⟨U, F, hU, hgU, hF, hag⟩ := hv (g₀ * c) (mul_mem' (g := g₀) hg₀ hc)
  let L := LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ c)
  have hL : ∀ x, L x = x * c := fun x => rfl
  refine ⟨L ⁻¹' U, fun x => F (L x), hU.preimage L.continuous, hgU,
    hF.comp L.contDiff.contDiffOn (fun x hx => hx), fun x hx hxH => ?_⟩
  have e := hag (x * c) hx (mul_mem' (g := x) hxH hc)
  show R.σ x (R.σ c v) = F (x * c)
  rw [← e]
  exact (sig_mul hR (a := x) hxH hc v).symm
end GlobalTheory.BesselMove
