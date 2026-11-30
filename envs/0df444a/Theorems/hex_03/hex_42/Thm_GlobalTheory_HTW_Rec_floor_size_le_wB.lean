-- Prove2me | Theorems.hex_03.hex_42.Thm_GlobalTheory_HTW_Rec_floor_size_le_wB
-- name    : GlobalTheory.HTW.Rec.floor_size_le_wB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:55:55.827734+00:00
-- url     : https://prove2.me/theorems/0342129a-e17f-5238-88e2-14ec1181eadd
-- title:
--   Rec: floor size le w B
-- statement:
--   The Rec construction uses the floor size le w B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MaxSizeAtNonThickPlaceLeWindowEnds.lean#L21-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MaxSizeAtNonThickPlaceLeWindowEnds.lean#L21-L52

import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MaxSizeAtNonThickPlaceLeWindowEnds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
noncomputable section
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec

theorem GlobalTheory.HTW.Rec.floor_size_le_wB {D : D7} (L : SizeData₂ D) (g : D.R.GG) (j : Fin D.R.m) (hg : ¬ Thick D.host g) :
    ((⌊(hcAt D g).e j⌋.toNat : ℕ) : ℝ) ≤ wB L := by sorry
