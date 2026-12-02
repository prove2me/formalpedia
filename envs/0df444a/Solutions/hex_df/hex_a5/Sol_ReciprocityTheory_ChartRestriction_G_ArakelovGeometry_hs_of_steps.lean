-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.hs_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:05.771086+00:00
-- url     : https://prove2.me/submissions/34df7ba5-f194-4e5c-bb57-a49c78d029dd

import Definitions.hex_af.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsSmoothPts
import Definitions.hex_32.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HSClosing
import Theorems.hex_26.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_projDeg_defect
import Theorems.hex_06.hex_86.Thm_ReciprocityTheory_GeometryOfNumbersTheory_hilbertSamuelDefect_projectiveSpace_isLittleO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
attribute [instance] GDatum.fieldΩ GDatum.charΩ GDatum.fintypeκ
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution (I : AllFam) (D : ℕ) (hA : StepA I D) (hT : StepT D) (hB : StepB I D)
    (hN : StepN D) (hM : StepM D) (hC : StepC I D) (hV : StepV I D) (d : GDatum D) :
    defect I D d.x d.m d.μ =o[atTop] pw D := by
  obtain ⟨d₂, hchi, htop, hdeg⟩ := hV
  have hH : hsDefect D (chiP D) (hhOf I D) =o[atTop] fun n : ℕ => (n : ℝ) ^ (D + 1) := by
    apply hilbertSamuelDefect_projectiveSpace_isLittleO
    obtain ⟨A, e, hAi, hPF, hlo⟩ := exists_projDeg_defect I D hA hT hB hN hM hC d₂
    rw [hdeg A e hAi hPF] at hlo
    have hc : chi d₂.x d₂.m d₂.μ = fun m => chiP D (2 * m) := funext hchi
    simp only [defect, hc, htop] at hlo
    push_cast at hlo
    exact hlo
  obtain ⟨A, e, -, -, hlo⟩ := exists_projDeg_defect I D hA hT hB hN hM hC d
  refine (hlo.add (hH.const_mul_left (projDeg (matAct A d.x) e : ℝ))).congr_left (fun n => ?_)
  ring
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
