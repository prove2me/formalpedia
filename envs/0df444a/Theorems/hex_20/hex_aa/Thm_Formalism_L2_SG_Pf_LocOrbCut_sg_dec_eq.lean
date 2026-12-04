-- Prove2me | Theorems.hex_20.hex_aa.Thm_Formalism_L2_SG_Pf_LocOrbCut_sg_dec_eq
-- name    : Formalism.L2.SG.Pf.LocOrbCut.sg_dec_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:01:06.056527+00:00
-- url     : https://prove2.me/theorems/20aaa443-a7b4-505c-a70a-8630dc3399b6
-- title:
--   Loc Orb Cut: sg dec eq
-- statement:
--   The Loc Orb Cut construction uses the sg dec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefPhaseL.lean#L17-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CoefPhaseL.lean#L17-L49

import Definitions.hex_28.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhase
import Definitions.hex_58.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPh
import Definitions.hex_03.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOrb
import Definitions.hex_cc.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefPhaseL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbCut
open MeasureTheory Formalism.MainNotions.S Formalism.L2.SG.Pf.LocOrbSumPf
open Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] [IsTopologicalRing E]

theorem Formalism.L2.SG.Pf.LocOrbCut.sg_dec_eq {m : ℕ} (a : Loc.Pt E (m + 1)) (l ρ l' ρ' : Matrix (Fin (m + 1)) (Fin (m + 1)) E)
    (hl : Formalism.DoubleCosetMeasures.IsLowUni l) (hρ : Formalism.DoubleCosetMeasures.IsUpUni ρ) (hl' : Formalism.DoubleCosetMeasures.IsLowUni l') (hρ' : Formalism.DoubleCosetMeasures.IsUpUni ρ')
    (h : l' * a.mat * ρ' = l * a.mat * ρ) :
    Loc.simpleLow l' + Loc.simpleUp ρ' = Loc.simpleLow l + Loc.simpleUp ρ := by sorry
