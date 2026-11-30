-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.projLogResC_of_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:21.221222+00:00
-- url     : https://prove2.me/submissions/37620ff9-d6af-4f19-b118-629dbad86550

import Definitions.hex_d3.hex_86.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHyp
import Definitions.hex_f3.hex_da.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjLogResCOfCR
import Theorems.hex_44.hex_e5.Thm_ReciprocityTheory_AnForm_R_fFinRes_projX
import Theorems.hex_c6.hex_1e.Thm_ReciprocityTheory_AnForm_R_interior_projB
import Theorems.hex_f0.hex_c3.Thm_ReciprocityTheory_AnForm_R_isReduced_projX
import Theorems.hex_54.hex_dd.Thm_ReciprocityTheory_AnForm_R_qe_projX
import Theorems.hex_01.hex_95.Thm_ReciprocityTheory_AnForm_R_sing_subset_projB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (hC : FinalTheorems.GFLogStC) (hQ : FinalTheorems.FinTypeQE) : ProjLogResC :=
  fun _ _ _ _ _ P _ hP hD hrad hsing hmin =>
    hC (projX P hP) ⟨toSpecC hP, inferInstance⟩ (qe_projX hP hQ) (isReduced_projX hP hrad) (fFinRes_projX hP) _
      (sing_subset_projB hP hD hQ hsing) (interior_projB hP hD hmin)
end ReciprocityTheory.AnForm.R
