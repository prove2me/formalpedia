-- Prove2me | Theorems.hex_2b.hex_4f.Thm_HKOT23_BHH_physicalPlacedHaar_eq_sitePlacement
-- name    : HKOT23.BHH.physicalPlacedHaar_eq_sitePlacement
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:24.154559+00:00
-- url     : https://prove2.me/theorems/2b4fe6e5-e3a9-5b4f-8000-b2542917679a
-- title:
--   Every adjacent Haar interaction is the placement of the same two-site projector
-- statement:
--   Let $b\ge2$, let $e\in\operatorname{Fin}(b-1)$, and let $k\in\mathbb N$ with $r=k+1$. Let $P_{e,k}$ be the actual Haar moment projector for a Haar-random $U(4)$ gate placed on physical wires $(e,e+1)$ of a register of quantum dimension $2^b$. Let $P_{4,k}$ be the canonical Haar moment matrix in quantum dimension four. Write $\mathcal R_{b,k}$ for the explicit physical moment reindexing fixed by the circuit bit order and $\mathcal S_e$ for ordered placement with identity on all untouched sites. Then
--   $$\mathcal R_{b,k}(P_{e,k})=\mathcal S_e\bigl(\mathcal R_{2,k}(P_{4,k})\bigr).$$
--   The site alphabet is $(\operatorname{Fin}(r)\to\operatorname{Fin}(2))^2$, and the resulting full-chain matrix has $2^{2br}$ rows and columns.
--
--   Thus the same two-site Haar matrix is placed at every adjacent edge in the physical coordinates of the actual open chain. This exact, spatially uniform interaction identity supplies no positive spectral-gap bound and does not prove HKOT23 Lemma C.1.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23PhysicalMomentPlacement.lean, lines 114–146 (source module Solutions.HKOT23PhysicalMomentPlacement). Supporting local-coordinate and Haar-averaging infrastructure for the actual BHH16 moment Hamiltonian (28)–(29), https://arxiv.org/pdf/1208.0692v4, and HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_29.hex_ae.Def_HKOT23Verified_HKOT23HaarMomentPositivity
import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_43.hex_9a.Def_HKOT23Verified_HKOT23LocalStepLaw
import Definitions.hex_dd.hex_7c.Def_HKOT23Verified_HKOT23PhysicalMomentCoordinates
import Definitions.hex_6c.hex_4c.Def_HKOT23Verified_HKOT23PhysicalMomentPlacement
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_9d.hex_d5.Thm_HKOT23_BHH_canonicalHaarMomentMatrix_eq_integral
import Theorems.hex_81.hex_5b.Thm_HKOT23_BHH_localEmbeddedMoment_physical_matrix
import Theorems.hex_72.hex_06.Thm_HKOT23_BHH_placedHaarProjector_eq_integral
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.physicalPlacedHaar_eq_sitePlacement {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    HKOT23.BHH.reindexMatrixCLM (HKOT23.BHH.physicalMomentChainEquiv k b) (HKOT23.BHH.placedHaarProjector hb edge k)=
      HKOT23.BHH.sitePlacementCLM (HKOT23.BHH.adjacentWires hb edge)
        (HKOT23.BHH.reindexMatrixCLM (HKOT23.BHH.physicalMomentChainEquiv k 2) (HKOT23.BHH.canonicalHaarMomentMatrix 4 k)) := by sorry
