-- Prove2me | solution 2 for HermitekLEAN.hermiteCoeff_phi0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:49.202386+00:00
-- url     : https://prove2.me/submissions/92ddc5c8-0316-45f4-b6a6-2d42706fa83c

module
public import Definitions.hex_63.hex_7b.Def_LeanPool_PhaseRetrieval_FourierParseval
public import Definitions.hex_6c.hex_78.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermite_Definitions
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Gamma
public import Definitions.hex_8e.hex_0a.Def_LeanPool_PhaseRetrieval_DimdPoly_Internal_Hermitek_TrueLevelBasis
set_option autoImplicit true
@[expose] public section
public section
open Complex MeasureTheory Real Finset
open scoped BigOperators Topology
noncomputable section
open HermitekLEAN
theorem solution :
    ∀ {k : ℕ} {G : ℂ → ℂ}, hermiteCoeff k G 0 = weightedInner G (phi0 k) := by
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
  | (try unfold weightedInner; try unfold phi0; first | rfl | omega | ring | norm_num | simp_all | grind)
