-- Prove2me | solution 3 for SYK.CLT.Setting.disorderMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:29.611573+00:00
-- url     : https://prove2.me/submissions/ae0fd053-3e8d-4ae5-bcb7-38793a0ae6d5

module
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
open SYK SYK.CLT
theorem solution {q : ℕ} (S : Setting q) (n : ℕ)
    (g : CouplingSpace (S.N n) q) :
    S.disorderMatrix n g = normalizedHamiltonian (S.params n) (S.majorana n) g := by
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
  | (try unfold S.disorderMatrix; try unfold normalizedHamiltonian; try unfold S.params; first | rfl | simp_all | ring | omega | grind | aesop)
