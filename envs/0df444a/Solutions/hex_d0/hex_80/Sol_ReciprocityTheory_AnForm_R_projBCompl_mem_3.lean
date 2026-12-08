-- Prove2me | solution 3 for ReciprocityTheory.AnForm.R.projBCompl_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:12:09.684773+00:00
-- url     : https://prove2.me/submissions/f68e6bd1-49e2-4340-945c-11a35363f9c2

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_fa.hex_3a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkIdEqMonomial
import Definitions.hex_b4.hex_5c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_Surj
import Definitions.hex_59.hex_9f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheaf
import Definitions.hex_3b.hex_6b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOffOfIsOpen
import Definitions.hex_68.hex_22.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WGermB
import Definitions.hex_b6.hex_69.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsSncDataW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
theorem solution {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
    (y : projX P hP) : y ∈ projBCompl P D hP ↔ y ∉ (projB P D hP : Set (projX P hP)) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold projX; first | tauto | simp_all | grind | aesop)
