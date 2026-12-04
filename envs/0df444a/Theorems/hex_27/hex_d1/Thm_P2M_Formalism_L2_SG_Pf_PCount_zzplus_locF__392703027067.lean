-- Prove2me | Theorems.hex_27.hex_d1.Thm_P2M_Formalism_L2_SG_Pf_PCount_zzplus_locF__392703027067
-- name    : P2M_Formalism_L2_SG_Pf_PCount_zzplus_locF__392703027067
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:36:04.288483+00:00
-- url     : https://prove2.me/theorems/27d1e5d1-c252-566e-9d95-b4fcd91b8f46
-- title:
--   P2 M Formalism L2 SG Pf PCount zzplus loc F  392703027067: P2 M Formalism L2 SG Pf PCount zzplus loc F  392703027067
-- statement:
--   The P2 M Formalism L2 SG Pf PCount zzplus loc F  392703027067 construction uses the P2 M Formalism L2 SG Pf PCount zzplus loc F  392703027067 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCount.lean#L513-L562
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PartnerCount.lean#L513-L562

import Definitions.hex_45.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBTup
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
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
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)

theorem P2M_Formalism_L2_SG_Pf_PCount_zzplus_locF__392703027067 (u u' : D.what₂.Word) (p : PlF D) (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' T'' : D.host.E}
    (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') (F'₂ : LFlag (VS D) D.R.rS T'')
    (Λ₂ : Submodule (Zd.M p).L.O (Vp D p)) :
    (locH Zd p).ZZplus ⟨Λ₂, (locTerm Zd p Λ F F' (Tu D u) (Tu D u')).f, locF' Zd p F'₂,
        ((Tu D u : ℕ) : (D.s.atP p).Fp), ((Tu D u' : ℕ) : (D.s.atP p).Fp)⟩ =
      CntLocal.ZZP (M := Zd.M) Zd.δ u u' p (ZhatL F F'₂) * LsDatumB.sgnP p := by sorry

alias «Formalism».«L2».«SG».«Pf».«PCount».«zzplus_locF'» := P2M_Formalism_L2_SG_Pf_PCount_zzplus_locF__392703027067
