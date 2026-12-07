-- Prove2me | solution 2 for SYK.CLT.Setting.disorderMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:01:59.517554+00:00
-- url     : https://prove2.me/submissions/7ba0962c-ce3e-4acc-bbb2-dc416e1694db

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
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
