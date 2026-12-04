-- Prove2me | solution 1 for PositivityTheory.RL.Der.schr_pure
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:41:04.572162+00:00
-- url     : https://prove2.me/submissions/fbc24b6e-e815-4413-9449-85829b0cedbe

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_e5.hex_0a.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_NormIterComp
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Theorems.hex_39.hex_e4.Thm_PositivityTheory_RL_Der_evI_add
import Theorems.hex_ae.hex_56.Thm_PositivityTheory_RL_Der_evI_realAd
import Theorems.hex_6a.hex_2f.Thm_PositivityTheory_RL_Der_linForm_apply
import Theorems.hex_ed.hex_d9.Thm_GlobalTheory_ThK_Dbl_Dense_phase_line
import Theorems.hex_9c.hex_1d.Thm_GlobalTheory_ThK_Dbl_Dense_evI_half_trace
import Theorems.hex_fb.hex_ad.Thm_GlobalTheory_ThK_Dbl_Dense_snd_eq_zero
import Theorems.hex_a6.hex_63.Thm_GlobalTheory_ThK_Dbl_Dense_linForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix SchwartzMap LineDeriv
open NumberField Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Der
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open scoped Classical
theorem solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {a b : κ → AF F} (ha : At (evI F) a) (hb : At (evI F) b)
    (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (g : (κ → Af F) → ℂ) (t : ℝ) :
    schr ψ (realAd F t • a, realAd F t • b) (pureA F f g) =
      pureA F (hl (fun i => evI F (a i)) (linForm fun i => evI F (b i)) t f) g := by
  have evI_mul : ∀ a b : AF F, evI F (a * b) = evI F a * evI F b := fun a b =>
    map_mul (InfiniteAdeleRing.ringEquiv_mixedSpace F) a.1 b.1
  have hat : At (evI F) (realAd F t • a) := fun s hs => by
    rw [smul_comm, ha s hs, smul_zero]
  funext x
  have e : (fun i => evI F ((x + realAd F t • a) i)) = (fun i => evI F (x i)) + t • fun i => evI F (a i) := by
    funext i
    simp [evI_add, evI_mul, evI_realAd, Algebra.smul_def]
  have e2 : (fun i => ((x + realAd F t • a) i).2) = fun i => (x i).2 := by
    funext i
    show (x i).2 + ((realAd F t • a) i).2 = _
    rw [GlobalTheory.ThK.Dbl.Dense.snd_eq_zero hat, add_zero]
  show ψ (x ⬝ᵥ (realAd F t • b) + ⅟(2 : AF F) * ((realAd F t • a) ⬝ᵥ (realAd F t • b))) *
      (f (fun i => evI F ((x + realAd F t • a) i)) * g (fun i => ((x + realAd F t • a) i).2)) =
    hl (fun i => evI F (a i)) (linForm fun i => evI F (b i)) t f (fun i => evI F (x i)) * g fun i => (x i).2
  rw [GlobalTheory.ThK.Dbl.Dense.phase_line ψ hψ _ _ x hb t, e, e2,
    GlobalTheory.ThK.Dbl.Dense.evI_half_trace]
  simp only [hl, PositivityTheory.RL.Der.linForm_apply, GlobalTheory.ThK.Dbl.Dense.linForm_apply, mul_assoc]
