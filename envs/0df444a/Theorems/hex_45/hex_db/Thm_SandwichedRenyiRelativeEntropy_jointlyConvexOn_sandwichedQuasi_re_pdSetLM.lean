-- Prove2me | Theorems.hex_45.hex_db.Thm_SandwichedRenyiRelativeEntropy_jointlyConvexOn_sandwichedQuasi_re_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.jointlyConvexOn_sandwichedQuasi_re_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:29:26.60565+00:00
-- url     : https://prove2.me/theorems/45db3a73-fda9-5299-b9e7-fad6c495a283
-- title:
--   Sandwiched Renyi Relative Entropy: jointly Convex On sandwiched Quasi re pd Set LM
-- statement:
--   Joint convexity of `(ρ, σ) ↦ Re Q_α(ρ‖σ)` on `pdSetLM × pdSetLM` for `α > 1`
--   (linear endomorphisms). The proof fixes the variational optimizer at the convex
--   combination, applies joint convexity of the fixed-optimizer functional, and bounds its
--   endpoint values by the quasi-relative entropy. The functional's convexity follows from
--   concavity of its sigma term and linearity of its rho term.
--
--   Source: arXiv:1306.5358v3, Proposition 3 (convexity part), p.2.
--   Source: this paper, arXiv:2607.05492v1, joint convexity of the quasi-relative entropy in
--   §4.D, p.31 (the displayed theorem).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L469-L506
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L469-L506

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open LiebAndoTrace GeneralizedPerspectiveFunction
open scoped MatrixOrder
universe u₃
variable {ℋ : Type u₃} [Qudit ℋ]
variable [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.jointlyConvexOn_sandwichedQuasi_re_pdSetLM {α : ℝ} (hα : 1 < α) :
    JointlyConvexOn pdSetLM pdSetLM (fun ρ σ : L ℋ => (sandwichedQuasi α ρ σ).re) := by sorry
