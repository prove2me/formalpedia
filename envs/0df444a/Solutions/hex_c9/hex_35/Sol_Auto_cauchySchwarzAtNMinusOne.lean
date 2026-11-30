-- Prove2me | solution 1 for Auto.cauchySchwarzAtNMinusOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:13:28.164606+00:00
-- url     : https://prove2.me/submissions/be7d2a62-321f-49f9-87e1-9b85bc15dfef

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_81.hex_03.Thm_Auto_cauchySchwarzLift_memW0
public import Theorems.hex_57.hex_44.Thm_Auto_doublyCauchySchwarzKernel_memW0
public import Theorems.hex_a1.hex_03.Thm_Auto_cauchySchwarzAtNMinusOne_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k J : ℕ) (hk : 1 ≤ k) (hJ : 1 ≤ J)
    (rho : Fin J → MKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (i : Fin k) (F : Fin (k + 1) → SchwartzMap (RealVector (k + 1)) ℝ)
    (hF : F ∈ normalizedFunctionTuples (k + 1)) :
    MemW0 (doublyCauchySchwarzKernel rho phi i) ∧
      MemW0 (cauchySchwarzLift rho phi) ∧
      |prismForm (k + 1) k hk (by omega)
        (doublyCauchySchwarzKernel rho phi i) (fun a x => F a x)| ≤
        sSup (Set.range (fun G : NormalizedFunctionTuple (k + 1) =>
          |prismForm (k + 1) (k + 1) (by omega) le_rfl
            (cauchySchwarzLift rho phi) (fun a x => G.1 a x)|)) := by
  refine ⟨?_, ?_, cauchySchwarzAtNMinusOne_bound k J hk hJ rho phi
    hrho hphi i F hF⟩
  · exact doublyCauchySchwarzKernel_memW0 (k + 1) J (by omega) hJ rho phi hrho hphi i
  · exact cauchySchwarzLift_memW0 k J rho phi hrho hphi
end Auto
