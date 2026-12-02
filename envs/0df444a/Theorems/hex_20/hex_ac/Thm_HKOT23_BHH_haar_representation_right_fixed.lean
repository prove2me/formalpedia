-- Prove2me | Theorems.hex_20.hex_ac.Thm_HKOT23_BHH_haar_representation_right_fixed
-- name    : HKOT23.BHH.haar_representation_right_fixed
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-01T22:39:17.019407+00:00
-- url     : https://prove2.me/theorems/20ace412-c553-5e22-b95a-bb278f904230
-- title:
--   Right invariance fixes the Haar representation average
-- statement:
--   Let $G$ be a group with a measurable space and measurable multiplication, $R$ a normed ring and normed real algebra, $\mu$ a right-invariant measure on $G$, and $T:G\to R$ an integrable monoid homomorphism. For every $g\in G$, $$\left(\int_G T(x)\,d\mu(x)\right)T(g)=\int_G T(x)\,d\mu(x).$$ No probability normalization or completeness hypothesis is imposed. The proof moves right multiplication inside the Bochner integral, applies the representation law, and uses right invariance of $\mu$.
-- source:
--   Source-aligned supporting formalization for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2) and BHH16 Eq. (3) (https://arxiv.org/pdf/1208.0692v4).

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.haar_representation_right_fixed {G R : Type*} [Group G]
    [MeasurableSpace G] [MeasurableMul G]
    [NormedRing R] [NormedAlgebra ℝ R]
    (μ : Measure G) [Measure.IsMulRightInvariant μ]
    (T : G →* R) (hT : Integrable T μ) (g : G) :
    (∫ x, T x ∂μ)*T g=(∫ x, T x ∂μ) := by sorry
