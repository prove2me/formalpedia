-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.I2.nA_epsprod_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:39:43.286517+00:00
-- url     : https://prove2.me/submissions/ef763af0-f57a-45dd-996d-20d3afdb7777

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_7f.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaNA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] (X : PT E)
theorem solution {n : ℕ} (γ : Fin n → Vsp X.dim) :
    (starRingEnd ℂ) (∏ k, (X.eps (γ k) : ℂ)) = ∏ k, (X.eps (γ k) : ℂ) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
