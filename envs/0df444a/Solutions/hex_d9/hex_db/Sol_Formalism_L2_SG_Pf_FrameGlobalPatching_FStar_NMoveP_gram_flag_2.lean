-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP.gram_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:46:19.268862+00:00
-- url     : https://prove2.me/submissions/da84241d-51de-44ec-acff-8a91300d2fde

import Mathlib
import Definitions.hex_0a.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFwd
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Theorems.hex_77.hex_fc.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_fvecC
import Theorems.hex_d4.hex_e6.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_fvecL
import Theorems.hex_98.hex_65.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_hT_z_e
import Theorems.hex_40.hex_49.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_z_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
variable {S} {r : ℕ}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
theorem _root_.solution {T : E} (P Q : FlagG S r T) (a c : Fin (r + 1)) :
    S.hT (Q.fvec a) (Q.fvec c) = S.hT (P.fvec a) (P.fvec c) := by
  refine Fin.lastCases ?_ (fun i => ?_) a
  · refine Fin.lastCases ?_ (fun j => ?_) c
    · rw [fvecL, fvecL, Q.z_norm, P.z_norm]
    · rw [fvecL, fvecL, fvecC, fvecC, PI.UnitaryGroupMassFormula.BetaLUniq.GN.hT_z_e, PI.UnitaryGroupMassFormula.BetaLUniq.GN.hT_z_e]
  · refine Fin.lastCases ?_ (fun j => ?_) c
    · rw [fvecL, fvecL, fvecC, fvecC, Q.z_orth, P.z_orth]
    · rw [fvecC, fvecC, fvecC, fvecC, Q.e_iso, P.e_iso]
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
