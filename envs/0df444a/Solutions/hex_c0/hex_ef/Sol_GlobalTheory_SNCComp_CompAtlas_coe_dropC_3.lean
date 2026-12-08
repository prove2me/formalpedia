-- Prove2me | solution 3 for GlobalTheory.SNCComp.CompAtlas.coe_dropC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:04.909816+00:00
-- url     : https://prove2.me/submissions/ca76a9f5-ffed-453e-a7e5-5db7b119444d

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_97.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCComp GlobalTheory.SNCComp.CompAtlas
open Set Topology Filter
noncomputable section
open scoped Classical
theorem solution {n : ℕ} (a : Fin (n + 1)) :
    (dropC a : (Fin (n + 1) → ℂ) → (Fin n → ℂ)) = fun p b => p (a.succAbove b) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold a.succAbove; first | rfl | simp_all | ring | omega | grind | aesop)
