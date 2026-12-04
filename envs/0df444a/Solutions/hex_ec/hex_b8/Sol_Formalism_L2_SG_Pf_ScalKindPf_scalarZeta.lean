-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalKindPf.scalarZeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:16:46.819178+00:00
-- url     : https://prove2.me/submissions/6a153649-8b72-4c46-9341-94d890592dec

import Mathlib
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Definitions.hex_18.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBAt
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Theorems.hex_94.hex_1a.Thm_Formalism_L2_SG_Pf_ScalKindPf_zeta_core
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_53.hex_6e.Thm_PI_ScalarPairDr_W_Tu_ne_zero
import Theorems.hex_90.hex_d6.Thm_PI_ScalarPairDr_W_X_le_spanE_XS
import Theorems.hex_92.hex_77.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_finrank_hS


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalKindPf
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
open Formalism.L2.SG.LsDatumB
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.ScalKindPf
theorem _root_.solution (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (hrows : IsRowReps D F0 what₂)
    (P : Formalism.L2.SG.Corank.Pair D u u' F0 what₂) (hsp : P.scalarPair) :
    Dr1 (lf D F0) P.fst.1 * Dr (lf D F0) P.snd.1 = Dr1 (lf D F0) P.snd.1 * Dr (lf D F0) P.fst.1 := by
  have hrow := hrows.1 P.lam P.mem
  have hXF : Xsp (lf D F0) ≤ spanE (VS D) (XLam P.lam (lf D F0)) := by
    rw [hrow.2.2]
    exact PI.ScalarPairDr.W.X_le_spanE_XS D F0
  have hXx : Xsp P.fst.1 ≤ spanE (VS D) (XLam P.lam P.fst.1) := by
    rw [P.fst.2.2.2.2]
    exact PI.ScalarPairDr.W.X_le_spanE_XS D P.fst.1.fl
  have hXy : Xsp P.snd.1 ≤ spanE (VS D) (XLam P.lam P.snd.1) := by
    rw [P.snd.2.2.2.2]
    exact PI.ScalarPairDr.W.X_le_spanE_XS D P.snd.1.fl
  exact zeta_core P.lam D.R.k (lf D F0) P.fst.1 P.snd.1 P.beta rfl P.fst.2.1.2 P.snd.2.1.2 hXF hXx hXy
    (PI.UnitaryGroupMassFormula.BetaLUniq.finrank_hS D) (PI.ScalarPairDr.W.Tu_ne_zero D u) P.G_fst P.G_snd hsp.1 hsp.2
end Formalism.L2.SG.Pf.ScalKindPf
