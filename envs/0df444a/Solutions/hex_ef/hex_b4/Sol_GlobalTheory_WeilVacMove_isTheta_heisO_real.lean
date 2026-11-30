-- Prove2me | solution 1 for GlobalTheory.WeilVacMove.isTheta_heisO_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:30:49.407259+00:00
-- url     : https://prove2.me/submissions/9222e098-9401-4e43-ae24-5fceb3c83b35

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Theorems.hex_a8.hex_4f.Thm_GlobalTheory_WeilVacMove_sm_translate
import Theorems.hex_55.hex_d8.Thm_GlobalTheory_WeilVacMove_snd_symplOH
import Theorems.hex_a7.hex_49.Thm_GlobalTheory_WeilVacMove_exists_log
import Theorems.hex_99.hex_08.Thm_GlobalTheory_WeilVacMove_heisO_quasi
import Theorems.hex_43.hex_de.Thm_GlobalTheory_WeilVacMove_heisO_fix_of_real
import Theorems.hex_ab.hex_04.Thm_GlobalTheory_WeilVacMove_continuous_of_level
import Theorems.hex_c1.hex_61.Thm_GlobalTheory_WeilVacMove_contDiff_phase
import Theorems.hex_6f.hex_c1.Thm_GlobalTheory_FockCompare_smooth_iff_sm_and_real_lines
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_RealLineAt_exists_inverse_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
namespace GlobalTheory.WeilVacMove
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {v : WO S T} (hv : v.map (finPart D) = 0) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) : IsThetaFunO ψ S T (heisO ψ S T v f) := by
  obtain ⟨θ, hθ⟩ := hψ.2.1
  obtain ⟨σ, h⟩ := GlobalTheory.RealLineAt.exists_inverse_chart hθ
  obtain ⟨lam, hl, hlam⟩ := exists_log hψ
  have hsm := (smooth_iff_sm_and_real_lines D θ σ h T S).1
  have hs : Sm (iotaW σ T S) (heisO ψ S T v f) := by
    have e : heisO ψ S T v f = fun w => Complex.exp (phase lam S T v w) * f (w + v) := by
      funext w
      rw [heisO, hlam _ (snd_symplOH S T w v (Or.inr hv))]
      rfl
    rw [e]
    exact sm_translate _ _ (contDiff_phase h hl v) f ((hsm f).1 hf.smooth) v
  have hlev : ∃ U : AddSubgroup (WO S T), IsOpen (U : Set (WO S T)) ∧
      ∀ u ∈ U, u.map (infPart D) = 0 → heisO ψ S T u (heisO ψ S T v f) = heisO ψ S T v f := by
    obtain ⟨U, hU, h1⟩ := hf.level
    exact ⟨U, hU, fun u hu h0 => heisO_fix_of_real u v h0 hv f (h1 u hu h0)⟩
  exact ⟨heisO_quasi ψ S T v f hf.quasi, hlev, continuous_of_level h hψ.1.1 _ hlev hs, (hsm _).2 hs⟩
end GlobalTheory.WeilVacMove
