-- Prove2me | Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
-- name    : HKOT23.measuredPairLaw_probability
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:00.63129+00:00
-- url     : https://prove2.me/theorems/47e61736-6d74-567c-b149-8b0ab0ba684a
-- title:
--   The basis-and-Born-outcome law is a probability measure
-- statement:
--   Let $d\in\mathbb N$, let $\mu$ be a probability measure on $\mathrm U(d)$, and let $u\in\mathbb C^d$ be a unit vector. Define the joint law of a basis $U$ and outcome $j$ by weighting $\mu$ times counting measure with $|(U^*u)_j|^2$. Then
--   $$\operatorname{measuredPairLaw}(\mu,u)\ \text{is a probability measure}.$$
--   Equivalently, its total mass is one.
--
--   This verifies that the explicitly defined classical-basis and Born-outcome sampling model is normalized.
-- source:
--   Local proved source: [Solutions/HKOT23MeasuredEnsembles.lean, lines 27–41](/home/krivi/internship/lean/Solutions/HKOT23MeasuredEnsembles.lean:27) (source module Solutions.HKOT23MeasuredEnsembles). HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2; this node is a local proved supporting result and does not close Appendix C.1.

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_b5.hex_7a.Thm_section5_unitary_act_norm
set_option autoImplicit false
open MeasureTheory
namespace HKOT23
end HKOT23
open HKOT23

theorem HKOT23.measuredPairLaw_probability {d : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) : IsProbabilityMeasure (HKOT23.measuredPairLaw μ u) := by sorry
