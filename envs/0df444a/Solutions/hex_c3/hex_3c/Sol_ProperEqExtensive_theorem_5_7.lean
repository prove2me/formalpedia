-- Prove2me | solution 1 for ProperEqExtensive.theorem_5_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:26:18.102549+00:00
-- url     : https://prove2.me/submissions/346e2ebe-4694-4097-bee8-5ed9b766d790
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_fe.hex_9a.Thm_ProperEqExtensive_T57_nearPE_total
import Theorems.hex_85.hex_67.Thm_ProperEqExtensive_T57_exactPE_polymatrix_total
import Theorems.hex_40.hex_45.Thm_ProperEqExtensive_T57_fixpa_reduction
import Theorems.hex_c6.hex_1b.Thm_ProperEqExtensive_T57_ppad_reduction
import Theorems.hex_58.hex_18.Thm_ProperEqExtensive_T57_pls_reduction
import Theorems.hex_ce.hex_c2.Thm_ProperEqExtensive_T57_cls_reduction

open ProperEqExtensive ProperEqExtensive.T57

theorem solution :
    InFIXPa (nearPEProblem fun _ => True) ∧
    InPPAD (exactPEProblem EFG.IsPolymatrix) ∧
    InPLS (nearPEProblem EFG.IsPotential) ∧
    InCLS (nearPEProblem fun Γ => Γ.IsPolymatrix ∧ Γ.IsPotential) :=
  ⟨⟨nearPE_total _, fixpa_reduction⟩, ⟨exactPE_polymatrix_total, ppad_reduction⟩,
    ⟨nearPE_total _, pls_reduction⟩, ⟨nearPE_total _, cls_reduction⟩⟩
