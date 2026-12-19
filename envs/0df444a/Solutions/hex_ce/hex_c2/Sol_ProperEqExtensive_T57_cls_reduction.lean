-- Prove2me | solution 1 for ProperEqExtensive.T57.cls_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:00:59.692279+00:00
-- url     : https://prove2.me/submissions/03110490-2da7-4509-8a4e-8e2cf846dd51

import Theorems.hex_3f.hex_62.Thm_ProperEqExtensive_PLS_pls_class
import Theorems.hex_43.hex_e7.Thm_ProperEqExtensive_PPADRed_ppad_class
import Theorems.hex_e7.hex_7d.Thm_ProperEqExtensive_CLSR_localopt_to_sosp
import Theorems.hex_be.hex_da.Thm_ProperEqExtensive_CLSR_ppad_to_eol
import Theorems.hex_59.hex_63.Thm_ProperEqExtensive_CLSR_quadratic_to_clo
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Theorems.hex_b3.hex_dc.Thm_ConstrSOSP_iter_pls_complete
import Theorems.hex_cf.hex_61.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_either_of_reduces
import Theorems.hex_99.hex_90.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_either_to_kkt2d
import Theorems.hex_84.hex_d2.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_kkt2d_to_linear2d
import Theorems.hex_42.hex_88.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_linear2d_to_quadratic

theorem solution : ProperEqExtensive.SearchReduces
    (ProperEqExtensive.nearPEProblem fun Γ => Γ.IsPolymatrix ∧ Γ.IsPotential)
    ProperEqExtensive.contLocalOptProblem := by
  let T : ProperEqExtensive.SearchProblem → TetrisHard.Rows.SearchProblem :=
    fun R => ⟨fun _ => True, fun x y => y ∈ R x⟩
  have toT : ∀ R R' : ProperEqExtensive.SearchProblem, ProperEqExtensive.SearchReduces R R' →
      CardinalMatching.SearchReduces (T R) (T R') := by
    rintro R R' ⟨f, g, hf, hg, h⟩
    exact ⟨f, g, hf, hg, fun x _ => ⟨trivial, fun y hy => h x y hy⟩⟩
  have ofT : ∀ R R' : ProperEqExtensive.SearchProblem,
      CardinalMatching.SearchReduces (T R) (T R') → ProperEqExtensive.SearchReduces R R' := by
    rintro R R' ⟨f, g, hf, hg, h⟩
    exact ⟨f, g, hf, hg, fun x y hy => (h x trivial).2 y hy⟩
  have tr := ConstrSOSP.searchReduces_trans
  have hI := tr _ _ _ (tr _ _ _ (toT _ _ (ProperEqExtensive.PLS.pls_class
      (fun Γ => Γ.IsPolymatrix ∧ Γ.IsPotential) (fun Γ h => h.2)))
    ProperEqExtensive.CLSR.localopt_to_sosp) ConstrSOSP.iter_pls_complete.1
  have hE := tr _ _ _ (toT _ _ (ProperEqExtensive.PPADRed.ppad_class
      (fun Γ => Γ.IsPolymatrix ∧ Γ.IsPotential) (fun Γ h => h.1)))
    ProperEqExtensive.CLSR.ppad_to_eol
  have h1 := NetworkEquilibriumCLS.LinearNash.FGHS22.either_of_reduces _ _ _ hE hI
  have h2 := tr _ _ _ (tr _ _ _ (tr _ _ _ (tr _ _ _ h1
    NetworkEquilibriumCLS.LinearNash.FGHS22.either_to_kkt2d)
    NetworkEquilibriumCLS.LinearNash.FGHS25.kkt2d_to_linear2d)
    NetworkEquilibriumCLS.LinearNash.FGHS25.linear2d_to_quadratic)
    ProperEqExtensive.CLSR.quadratic_to_clo
  exact ofT _ _ h2
