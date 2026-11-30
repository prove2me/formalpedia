-- Prove2me | solution 1 for Auto.aux_doublyCancellativeLift_sSup_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:11:33.07652+00:00
-- url     : https://prove2.me/submissions/a7481743-b129-4d9f-ad76-3295faf43ad0

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_cb.hex_1f.Thm_Auto_aux_doublyCancellativeLift_prism_le
public import Theorems.hex_b5.hex_35.Thm_Auto_aux_doublyCancellativeLift_prism_nonnegative
public import Theorems.hex_0b.hex_9e.Thm_Auto_aux_bddAbove_doublyCancellativeLift_prismForms


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n J : ℕ) (hn : 2 ≤ n) (hJ : 1 ≤ J)
    (rho rhotilde : Fin J → KKernel (n - 1))
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hrhotilde : ∀ j, MemW0 (rhotilde j)) (hphi : ∀ j, MemW0 (phi j))
    (hle : ∀ j u, |rho j u| ≤ |rhotilde j u|)
    (F0 : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF0 : F0 ∈ normalizedFunctionTuples n) :
    sSup (Set.range (fun G : NormalizedFunctionTuple n =>
      |prismBrascampLiebForm n n (by omega) le_rfl
        (doublyCancellativeLift n J (by omega) rho phi) (fun i x => G.1 i x)|)) ≤
      sSup (Set.range (fun G : NormalizedFunctionTuple n =>
        |prismBrascampLiebForm n n (by omega) le_rfl
          (doublyCancellativeLift n J (by omega) rhotilde phi) (fun i x => G.1 i x)|)) := by
  have hBdd := aux_bddAbove_doublyCancellativeLift_prismForms n J (by omega) hJ
    rhotilde phi hrhotilde hphi
  apply csSup_le
  · exact ⟨_, ⟨⟨F0, hF0⟩, rfl⟩⟩
  rintro _ ⟨G, rfl⟩
  have hLeftNonneg := aux_doublyCancellativeLift_prism_nonnegative n J hn
    rho phi hrho hphi G.1 G.2
  have hRightNonneg := aux_doublyCancellativeLift_prism_nonnegative n J hn
    rhotilde phi hrhotilde hphi G.1 G.2
  have hPoint := aux_doublyCancellativeLift_prism_le n J hn rho rhotilde phi
    hrho hrhotilde hphi hle G.1 G.2
  calc
    |prismBrascampLiebForm n n (by omega) le_rfl
        (doublyCancellativeLift n J (by omega) rho phi) (fun i x => G.1 i x)| =
        prismBrascampLiebForm n n (by omega) le_rfl
          (doublyCancellativeLift n J (by omega) rho phi) (fun i x => G.1 i x) :=
      abs_of_nonneg hLeftNonneg
    _ ≤ prismBrascampLiebForm n n (by omega) le_rfl
          (doublyCancellativeLift n J (by omega) rhotilde phi) (fun i x => G.1 i x) := hPoint
    _ = |prismBrascampLiebForm n n (by omega) le_rfl
          (doublyCancellativeLift n J (by omega) rhotilde phi) (fun i x => G.1 i x)| :=
      (abs_of_nonneg hRightNonneg).symm
    _ ≤ sSup (Set.range (fun G : NormalizedFunctionTuple n =>
          |prismBrascampLiebForm n n (by omega) le_rfl
            (doublyCancellativeLift n J (by omega) rhotilde phi)
              (fun i x => G.1 i x)|)) :=
      le_csSup hBdd ⟨G, rfl⟩
end Auto
