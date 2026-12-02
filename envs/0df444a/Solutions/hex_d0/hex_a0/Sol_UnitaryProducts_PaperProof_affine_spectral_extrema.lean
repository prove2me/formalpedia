-- Prove2me | solution 1 for UnitaryProducts.PaperProof.affine_spectral_extrema
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:16:24.619978+00:00
-- url     : https://prove2.me/submissions/f8989c14-2bb7-4889-bc9d-9f1e8aa87311

module
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Theorems.hex_bc.hex_4b.Thm_UnitaryProducts_PaperProof_affine_eigenvalues_interval

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {A B : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {s : ℝ} (hs : s ∈ J) :
    sSup (range (isHermitian_jumpSegment hA hB s).eigenvalues) ≤
      (1 - s) * sSup (range hA.eigenvalues) + s * sSup (range hB.eigenvalues) ∧
    (1 - s) * sInf (range hA.eigenvalues) + s * sInf (range hB.eigenvalues) ≤
      sInf (range (isHermitian_jumpSegment hA hB s).eigenvalues) := by
  have hbounds {C : 𝕄} (hC : C.IsHermitian) (p : Fin d) :
      hC.eigenvalues p ∈ Icc (sInf (range hC.eigenvalues)) (sSup (range hC.eigenvalues)) :=
    ⟨csInf_le (finite_range _).bddBelow ⟨p, rfl⟩,
      le_csSup (finite_range _).bddAbove ⟨p, rfl⟩⟩
  have hev := affine_eigenvalues_interval hA hB (hbounds hA) (hbounds hB) hs
  have hne : (range (isHermitian_jumpSegment hA hB s).eigenvalues).Nonempty :=
    ⟨_, 0, rfl⟩
  constructor
  · apply csSup_le hne
    rintro x ⟨p, rfl⟩
    exact (hev p).2
  · apply le_csInf hne
    rintro x ⟨p, rfl⟩
    exact (hev p).1
end UnitaryProducts.PaperProof
