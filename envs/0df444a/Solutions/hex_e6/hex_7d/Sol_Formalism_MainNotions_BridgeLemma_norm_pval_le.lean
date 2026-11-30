-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.norm_pval_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:05:31.864598+00:00
-- url     : https://prove2.me/submissions/00b5154b-1e22-4646-83f6-f40b1dd168bd

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_99.hex_75.Thm_Formalism_MainNotions_BridgeLemma_d_norm_hsInner_le
import Theorems.hex_d9.hex_7c.Thm_Formalism_MainNotions_BridgeLemma_d_hsNormSq_comp_isom
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (X : TermTie D) {u u' : D.what₂.Word} (p : D.s.Pair u u') : ‖D.s.pval p‖ ≤ wP X p := by
  rw [X.pval_eq p, norm_mul, norm_mul, X.chi_norm p, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (X.wRow_pos p)]
  unfold wP aT
  refine mul_le_mul_of_nonneg_left ?_ (X.wRow_pos p).le
  have h := d_norm_hsInner_le ((X.Jt (D.s.pfst p)).comp (X.piB p)) (X.Jt (D.s.psnd p))
  rwa [d_hsNormSq_comp_isom _ _ (X.piB_unit p)] at h
end Formalism.MainNotions.BridgeLemma
