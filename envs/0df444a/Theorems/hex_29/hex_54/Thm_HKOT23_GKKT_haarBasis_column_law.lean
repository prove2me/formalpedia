-- Prove2me | Theorems.hex_29.hex_54.Thm_HKOT23_GKKT_haarBasis_column_law
-- name    : HKOT23.GKKT.haarBasis_column_law
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:47.797086+00:00
-- url     : https://prove2.me/theorems/2954eac6-d905-54e3-84c8-89038e1be738
-- title:
--   Every column of a Haar basis has the pure Haar vector law
-- statement:
--   Let $d\ge1$, let $H$ be a Haar basis law on $\mathrm U(d)$, and fix a column index $j\in\{0,\ldots,d-1\}$. Then
--   $$(U\mapsto Ue_j)_*H.\mathrm{law}=\mathrm{pureHaar}(H).$$
--
--   Thus every column of a Haar-distributed basis has the same pure-state Haar law. This identity is used to calculate the distribution of a Born-selected Haar column.
-- source:
--   Local Lean source: `Solutions/HKOT23HaarColumns.lean`, lines 19–41 (module `Solutions.HKOT23HaarColumns`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Definitions.hex_d1.hex_e7.Def_HKOT23Verified_HKOT23HaarColumns
import Definitions.hex_55.hex_2c.Def_HKOT23Verified_HKOT23HaarRightInvariant
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_cb.hex_ab.Thm_HKOT23_GKKT_haarBasis_map_mul_right
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)
attribute [local instance] HKOT23.GKKT.haarColumnsSourceMeasurable

theorem HKOT23.GKKT.haarBasis_column_law {d : ℕ} (hd : 0 < d) (H : HaarBasis d) (j : Fin d) :
    H.law.map (fun U => fun i => U.val i j)=pureHaar H := by sorry
