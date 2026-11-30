-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegBound.continuous_inf_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:39:39.31817+00:00
-- url     : https://prove2.me/submissions/88ec4aa7-ec66-4980-90cf-fd129d4bb8a5

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_49.hex_4f.Thm_GlobalTheory_CompanionTheory_DegBound_continuous_cV
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
namespace GlobalTheory.CompanionTheory.DegBound
theorem _root_.solution (v : InfinitePlace E) (C : Matrix (Fin n) (Fin k) (Ad E))
    (h : ∀ x : GA E n, nI (((x⁻¹ : GA E n).val * C).map (cV v)) ≠ 0) :
    Continuous fun x : GA E n => Real.log (nI (((x⁻¹ : GA E n).val * C).map (cV v))) := by
  have hB : Continuous fun x : GA E n => (((x⁻¹ : GA E n).val * C).map (cV v)) :=
    ((Units.continuous_val.comp continuous_inv).matrix_mul continuous_const).matrix_map (continuous_cV v)
  refine Continuous.log ?_ h
  exact Complex.continuous_re.comp (hB.matrix_conjTranspose.matrix_mul hB).matrix_det
end GlobalTheory.CompanionTheory.DegBound
