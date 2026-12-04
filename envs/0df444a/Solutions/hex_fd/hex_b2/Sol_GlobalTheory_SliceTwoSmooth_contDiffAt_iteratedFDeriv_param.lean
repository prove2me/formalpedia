-- Prove2me | solution 1 for GlobalTheory.SliceTwoSmooth.contDiffAt_iteratedFDeriv_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:35:22.528164+00:00
-- url     : https://prove2.me/submissions/42ae7914-0d86-4aec-b440-ef8e3c28c520

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_aa.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkGLOneCorner
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_57.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermSliceCuspForm
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.SliceTwoSmooth
open Topology Filter
open scoped ContDiff
variable {X P : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [FiniteDimensional ℝ P]
namespace GlobalTheory.SliceTwoSmooth
theorem _root_.solution {M F : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : M → P → F) {O : Set (M × P)}
    (hΦ : ∀ q ∈ O, ContDiffAt ℝ ∞ (Function.uncurry Φ) q) (m : ℕ) :
    ∀ q ∈ O, ContDiffAt ℝ ∞ (fun q : M × P => iteratedFDeriv ℝ m (Φ q.1) q.2) q := by
  induction m with
  | zero =>
    intro q hq
    have e : (fun q : M × P => iteratedFDeriv ℝ 0 (Φ q.1) q.2) =
        fun q => (continuousMultilinearCurryFin0 ℝ P F).symm (Function.uncurry Φ q) := by
      funext q; rw [iteratedFDeriv_zero_eq_comp]; rfl
    rw [e]
    exact (continuousMultilinearCurryFin0 ℝ P F).symm.contDiff.contDiffAt.comp q (hΦ q hq)
  | succ m ih =>
    intro q hq
    have e : (fun q : M × P => iteratedFDeriv ℝ (m + 1) (Φ q.1) q.2) =
        fun q => (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => P) F).symm
          (fderiv ℝ (fun z => iteratedFDeriv ℝ m (Φ q.1) z) q.2) := by
      funext q; rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    rw [e]
    refine (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => P) F).symm.contDiff.contDiffAt.comp q ?_
    refine ContDiffAt.fderiv (f := fun (q : M × P) (z : P) => iteratedFDeriv ℝ m (Φ q.1) z) (g := Prod.snd)
      ?_ contDiffAt_snd le_rfl
    have hg : ContDiffAt ℝ ∞ (fun p : (M × P) × P => (p.1.1, p.2)) (q, q.2) :=
      (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
    exact (ih (q.1, q.2) hq).comp (q, q.2) hg
end GlobalTheory.SliceTwoSmooth
