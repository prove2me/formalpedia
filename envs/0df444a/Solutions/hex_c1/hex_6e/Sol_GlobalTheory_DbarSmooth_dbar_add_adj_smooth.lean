-- Prove2me | solution 1 for GlobalTheory.DbarSmooth.dbar_add_adj_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:36:41.093508+00:00
-- url     : https://prove2.me/submissions/5504d4b6-fed6-44ef-acca-b1332ce88b4d

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_84.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmooth
import Theorems.hex_0f.hex_7a.Thm_GlobalTheory_DbarSmooth_contDiffOn_d01
import Theorems.hex_7c.hex_2b.Thm_GlobalTheory_DbarSmooth_contDiffOn_d10
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_DbarSmooth_contDiffOn_d10_scalar
import Theorems.hex_f7.hex_c0.Thm_GlobalTheory_DbarSmooth_contDiffOn_wedge
import Theorems.hex_3d.hex_8b.Thm_GlobalTheory_DbarSmooth_contDiffOn_contr
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_ba.hex_0c.Thm_GlobalTheory_ThetaMetSmooth_entry_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DbarSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.DbarSmooth
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
    (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) →
    (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ s (cov B g) →
    ContDiffOn ℝ ∞ (fun Q => dbarV s Q + dbarAdj τ h s Q) (cov B g) := by
  intro E _ _ _ g n B τ h s hτ hh hpos hs
  have hU : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hlog : ContDiffOn ℝ ∞ (fun Q => (Real.log (h Q) : ℂ)) (cov B g) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hh.log fun Q hQ => (hpos Q hQ).ne')
  have him : ∀ a c, ContDiffOn ℝ ∞ (fun Q : Pt E g => (2 * imPart τ Q.1 a c : ℂ)) (cov B g) :=
    fun a c => contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Complex.imCLM.contDiff.comp_contDiffOn (GlobalTheory.ThetaMetSmooth.entry_smooth hτ a c)))
  refine ContDiffOn.add ?_ ?_
  · unfold dbarV
    exact ContDiffOn.sum fun a _ => contDiffOn_wedge _ (contDiffOn_d01 hU hs _)
  · unfold dbarAdj pointDifference
    refine ContDiffOn.neg (ContDiffOn.sum fun a _ => ContDiffOn.sum fun c _ => ?_)
    exact (him a c).smul (contDiffOn_contr _
      ((contDiffOn_d10 hU hs _).add ((contDiffOn_d10_scalar hU hlog _).smul hs)))
end GlobalTheory.DbarSmooth
