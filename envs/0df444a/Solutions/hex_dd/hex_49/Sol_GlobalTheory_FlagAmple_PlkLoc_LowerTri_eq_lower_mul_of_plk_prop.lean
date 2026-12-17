-- Prove2me | solution 1 for GlobalTheory.FlagAmple.PlkLoc.LowerTri.eq_lower_mul_of_plk_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:04:06.951171+00:00
-- url     : https://prove2.me/submissions/c93025fe-f82d-4a37-9bf3-2b3671d9cdf5

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_7d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerMatricesLowerTriangular
import Theorems.hex_3f.hex_1f.Thm_GlobalTheory_FlagAmple_PlkLoc_LowerTri_exists_lower_of_rows
import Theorems.hex_87.hex_b6.Thm_GlobalTheory_FlagAmple_PlkLoc_LowerTri_row_mem_span
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.PlkLoc GlobalTheory.FlagAmple.PlkLoc.LowerTri
open GlobalTheory.FlagEmb
namespace GlobalTheory.FlagAmple.PlkLoc.LowerTri
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (K : Type) [Field K] (M M' : GlobalTheory.FlagBundle.Mat S.Dw.mult K), (∀ τ, IsUnit (M τ).det) → (∀ τ, IsUnit (M' τ).det) → (∀ x : GlobalTheory.FlagAmple.Step S.Dw, ∃ u : Kˣ, GlobalTheory.FlagAmple.PlkLoc.plkFn M x = (u : K) • GlobalTheory.FlagAmple.PlkLoc.plkFn M' x) → ∀ τ, ∃ L : Matrix (Fin (S.Dw.mult τ)) (Fin (S.Dw.mult τ)) K, M τ = L * M' τ ∧ ∀ i l, i < l → L i l = 0 := by
  intro D A N j S K _ M M' _ hM' hp τ
  refine exists_lower_of_rows (M τ) (M' τ) (hM' τ) fun i => ?_
  by_cases h : (i : ℕ) + 1 < S.Dw.mult τ
  · obtain ⟨u, hu⟩ := hp ⟨τ, ⟨⟨(i : ℕ) + 1, h⟩, Nat.succ_pos _⟩⟩
    exact row_mem_span (M τ) (M' τ) (hM' τ) i h ⟨u, hu⟩
  · refine ⟨Matrix.vecMul (M τ i) (M' τ)⁻¹, fun l hl => ?_, ?_⟩
    · exfalso
      have h1 := Fin.lt_def.1 hl
      have h2 := l.2
      omega
    · rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (hM' τ), Matrix.vecMul_one]
end GlobalTheory.FlagAmple.PlkLoc.LowerTri
