-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.tauOne_of_orbit_and_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:07:30.596327+00:00
-- url     : https://prove2.me/submissions/91abff8f-22dc-4aea-a1bf-fdde65bb6459

import Definitions.hex_38.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountP
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
import Theorems.hex_5b.hex_e1.Thm_Formalism_L2_SG_Pf_PCount_ptT_eq
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_dd.hex_96.Thm_Formalism_L2_SG_Pf_PCount_clsOf_orb
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
variable {Zd u u' F0 what₂}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution (hN : PairVal.NormRepExists D u u' F0 what₂) (hrows : IsRowReps D F0 what₂)
    (hZ : ZZOrbT Zd u u' F0 what₂) (hS : ClsSgn Zd) : Tau1 Zd u u' F0 what₂ := by
  intro γ w hγ p
  have hpt := ptT_eq hN hrows hγ
  obtain ⟨l, ρ, l', ρ', hl, hρ, hl', hρ', e1, e2⟩ := hZ γ w hγ p
  unfold thT thL
  rw [hpt]
  show clsOf (Zd.M p) (CntLocal.ZZP (M := Zd.M) Zd.δ u u' p (zT γ) +
      cornE p (cornerSh Zd.δ (D.mem u).A.T (D.mem u').A.T p w)) = _
  rw [← hS p, clsOf_orb hl hρ hl' hρ' e1 e2]
end Formalism.L2.SG.Pf.PCount
