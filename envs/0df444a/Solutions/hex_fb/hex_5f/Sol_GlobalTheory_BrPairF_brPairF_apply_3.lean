-- Prove2me | solution 3 for GlobalTheory.BrPairF.brPairF_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:58:14.245488+00:00
-- url     : https://prove2.me/submissions/c0a482d6-2386-481d-bc60-addb7c73b5a0

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BrPairFApply
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory GlobalTheory.BrPairF
variable {K ι : Type} [Field K] [Fintype ι] {n N : ℕ}
theorem solution (σ : ι → DomWeight n) (hN : N = n + 1) (Λ : ι → DomWeight N) (u : VV K Λ)
    (v : VV K fun τ => (σ τ).dual) :
    brPairF σ hN Λ u v = pairBK σ (Formalism.L2.Col.Br.brStd hN Λ σ u) ((GlobalTheory.FunObj.funEquiv σ).symm v) := by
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
  | (try unfold brPairF; try unfold pairBK; try unfold Formalism.L2.Col.Br.brStd; first | rfl | simp_all | ring | omega | grind | aesop)
