-- Prove2me | solution 1 for CompanionTheory.LimBd.Main.wsp_eig
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:43:18.333269+00:00
-- url     : https://prove2.me/submissions/7d631d60-84d0-4f41-9137-e11f6b2b9687

import Definitions.hex_0a.hex_93.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_ZuckDualTOfZuckDual
import Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
import Definitions.hex_5c.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPfKFin
import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Theorems.hex_b4.hex_e7.Thm_CompanionTheory_LimBd_Main_wsp_smooth
import Theorems.hex_1b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_glev0
import Theorems.hex_19.hex_92.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_CV
import Theorems.hex_19.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_smul_in
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.LimBd CompanionTheory.LimBd.Main
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP PI.UpqRep Matrix
open scoped InnerProductSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
variable {ε : Fin (2 * r + k + 1) → Bool} {μ μ' : Fin (2 * r + k + 1) → ℝ}
theorem solution (hK : PI.KFinSmooth) (hS : CoefSmooth) (hE : CoefEig) (Y : ℂ) {F : B.Mat k r → (Wq →L[ℂ] Wp)}
    (hF : F ∈ Wsp k r Wp Wq ε μ) :
    ∀ g ∈ B.GV k r, Q.CV k r Y F g = Formalism.QuantumDeterminants.capP (fun s => (μ s : ℂ)) Y • F g := by
  have hG := Dx1.LZ.good_CV (k := k) (r := r) (E := Wq →L[ℂ] Wp) Y
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨φ, T, hφ, rfl⟩ := h
    exact hE k r ε μ φ Wp Wq T hφ Y
  | zero =>
    intro g hg
    rw [Pi.zero_apply, smul_zero]
    exact hG.map_zero (Dx1.LZ.glev0 hg)
  | add F F' hF hF' h h' =>
    intro g hg
    have e := hG.lin F F' 1 (wsp_smooth hK hS hF) (wsp_smooth hK hS hF') g (Dx1.LZ.glev0 hg)
    simp only [one_smul] at e
    rw [Pi.add_apply, smul_add, ← h g hg, ← h' g hg]
    exact e
  | smul c F hF h =>
    intro g hg
    have e := Dx1.LZ.good_smul_in hG (wsp_smooth hK hS hF) c (Dx1.LZ.glev0 hg)
    rw [Pi.smul_apply, smul_comm, ← h g hg]
    exact e
