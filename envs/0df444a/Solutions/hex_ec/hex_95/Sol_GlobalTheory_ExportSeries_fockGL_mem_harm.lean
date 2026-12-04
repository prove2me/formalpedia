-- Prove2me | solution 1 for GlobalTheory.ExportSeries.fockGL_mem_harm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:28:55.857662+00:00
-- url     : https://prove2.me/submissions/54be2443-d8ba-4322-b6b7-46509321ecf0

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix MvPolynomial
open Formalism.IndefR.Links (PolF)
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {m n : ℕ}
namespace GlobalTheory.ExportSeries
theorem _root_.solution (w : Weight D n) (B u : GLR D n) {P : PolF D m n} (h : P ∈ harm m w B) :
    fockGL m w B u P ∈ harm m w B := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u', rfl⟩ := h
    refine Submodule.subset_span ⟨u * u', ?_⟩
    beta_reduce
    rw [MonoidHom.map_mul, Module.End.mul_apply]
  | zero => rw [LinearMap.map_zero]; exact zero_mem _
  | add _ _ _ _ h1 h2 => rw [LinearMap.map_add]; exact add_mem h1 h2
  | smul c _ _ h1 => rw [LinearMap.map_smul]; exact Submodule.smul_mem _ c h1
end GlobalTheory.ExportSeries
