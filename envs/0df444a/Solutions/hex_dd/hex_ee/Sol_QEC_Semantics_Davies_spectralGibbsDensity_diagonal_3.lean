-- Prove2me | solution 3 for QEC.Semantics.Davies.spectralGibbsDensity_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:49.523007+00:00
-- url     : https://prove2.me/submissions/c7d2ac63-a016-4543-b58f-001845cdb1c5

import Definitions.hex_a8.hex_4a.Def_QEC_Semantics_Dynamics_Davies_Spectral
import Definitions.hex_ec.hex_3e.Def_QEC_Semantics_Dynamics_Davies_Stationarity
set_option autoImplicit false
open QEC QEC.Semantics QEC.Semantics.Davies
open Classical ThermalEncoding
open scoped BigOperators
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteQuantumSystem V]
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
theorem solution (b : OrthonormalBasis ι ℂ V)
    (e : ι → ℝ) (β : ℝ) :
    (spectralGibbsDensity b e β).toOperator = diagonal b (gibbsProbability β e) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold spectralGibbsDensity; try unfold toOperator; try unfold diagonal; first | rfl | ring | abel | norm_num | simp_all | grind)
