-- Prove2me | Theorems.hex_44.hex_dd.Thm_HKOT23_BHH_sparseEntryEmbedding_moment
-- name    : HKOT23.BHH.sparseEntryEmbedding_moment
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:34.482967+00:00
-- url     : https://prove2.me/theorems/44ddae57-6ab9-5a80-a199-ad8d1f14d597
-- title:
--   Tensor moments of a sparse local matrix embedding
-- statement:
--   Let A be a complex d by d matrix, let f map D global basis indices to d local indices, and let R(x,y) be any predicate on global pairs. Embed A by the entry A(f(x),f(y)) when R(x,y) holds, and zero otherwise. For any paired moment indices x,y of order k+1, its paired tensor moment equals the local tensor moment at the componentwise restricted indices exactly when R holds for both the left and right words in every tensor position; otherwise the entry is zero. No unitarity, injectivity, or positivity assumption is needed. This is the exact sparse-entry identity used for actual local-gate moment placement.
-- source:
--   Solutions/HKOT23SparseMomentFeatures.lean, sparseEntryEmbedding_moment; HKOT23 Appendix C and BHH16 tensor moments.

import Definitions.hex_e9.hex_08.Def_HKOT23Verified_HKOT23SparseMomentFeatures
import Definitions.hex_a6.hex_dc.Def_HKOT23Verified_HKOT23SparseMomentIndices
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

open Classical in

theorem HKOT23.BHH.sparseEntryEmbedding_moment {d D k : ℕ}
    (allowed : Fin D → Fin D → Prop) (restrict : Fin D → Fin d)
    (A : Matrix (Fin d) (Fin d) ℂ) (x y : HKOT23.MomentIndex D k) :
    HKOT23.tpeMomentMatrix (HKOT23.BHH.sparseEntryEmbedding allowed restrict A) x y=
      if HKOT23.BHH.sparseMomentAllowed allowed x y then
        HKOT23.tpeMomentMatrix A (HKOT23.BHH.restrictMomentIndex restrict x) (HKOT23.BHH.restrictMomentIndex restrict y)
      else 0 := by sorry
