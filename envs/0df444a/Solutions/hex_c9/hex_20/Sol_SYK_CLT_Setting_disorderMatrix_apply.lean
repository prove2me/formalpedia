-- Prove2me | solution 1 for SYK.CLT.Setting.disorderMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:41.576261+00:00
-- url     : https://prove2.me/submissions/0b74431d-aabc-452c-ac5a-2c12a21fbd68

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
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q) (n : ℕ)
    (g : CouplingSpace (S.N n) q) :
    S.disorderMatrix n g = normalizedHamiltonian (S.params n) (S.majorana n) g := rfl
end Setting
end SYK.CLT
