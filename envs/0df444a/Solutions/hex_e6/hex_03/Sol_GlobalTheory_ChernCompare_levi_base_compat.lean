-- Prove2me | solution 1 for GlobalTheory.ChernCompare.levi_base_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:32:23.899803+00:00
-- url     : https://prove2.me/submissions/454b5e8e-68f0-403a-b76a-3abc95045306

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Theorems.hex_9f.hex_fa.Thm_GlobalTheory_ChernCompare_pot_contDiffAt
import Theorems.hex_3b.hex_bf.Thm_ReciprocityTheory_AnForm_M_PLAux_analyticAt_compat_fun
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChernCompare
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.ChernCompare
theorem _root_.solution {A : FinHolAtlas e X} {P : LocPot X} (hP : IsPotential A P)
    {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hψ : IsCompatChart A ψ) (x : X) {z : Fin e → ℂ}
    (hz : z ∈ ψ.target) (hx : ψ.symm z ∈ P.U x) (w : Fin e → ℂ) :
    levi (P.φ (ψ.symm z) ∘ ψ.symm) z w = levi (P.φ x ∘ ψ.symm) z w := by
  obtain ⟨W, hWo, hyW, G, hG, hGeq⟩ := hP.2 (ψ.symm z) x (ψ.symm z) ⟨P.mem_U _, hx⟩
  have hVo : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (W ∩ P.U (ψ.symm z) ∩ P.U x)) :=
    ψ.isOpen_inter_preimage_symm ((hWo.inter (P.isOpen_U _)).inter (P.isOpen_U x))
  have hyV : z ∈ ψ.target ∩ ψ.symm ⁻¹' (W ∩ P.U (ψ.symm z) ∩ P.U x) :=
    ⟨hz, ⟨⟨hyW, P.mem_U _⟩, hx⟩⟩
  have hGa : AnalyticAt ℂ (G ∘ ψ.symm) z :=
    ReciprocityTheory.AnForm.M.PLAux.analyticAt_compat_fun hψ hG hz hyW
  have hRe : ContDiffAt ℝ 2 (fun u => ((G ∘ ψ.symm) u).re) z := by
    have := (Complex.reCLM.contDiff (n := 2)).contDiffAt.comp z
      (hGa.restrictScalars (𝕜 := ℝ)).contDiffAt
    simpa [Function.comp_def] using this
  have h1 : (P.φ (ψ.symm z) ∘ ψ.symm) =ᶠ[𝓝 z]
      (fun u => (P.φ x ∘ ψ.symm) u + 1 * ((G ∘ ψ.symm) u).re) := by
    filter_upwards [hVo.mem_nhds hyV] with u hu
    have := hGeq (ψ.symm u) hu.2
    simp only [Function.comp_apply]
    linarith
  rw [levi_congr h1, levi_add_smul 1 (pot_contDiffAt hP hψ x hz hx) hRe, levi_re_analytic hGa]
  ring
end GlobalTheory.ChernCompare
