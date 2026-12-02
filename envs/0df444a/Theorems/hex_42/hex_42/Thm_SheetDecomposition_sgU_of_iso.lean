-- Prove2me | Theorems.hex_42.hex_42.Thm_SheetDecomposition_sgU_of_iso
-- name    : SheetDecomposition.sgU_of_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:23:18.931284+00:00
-- url     : https://prove2.me/theorems/42421eb8-6682-59db-89ef-e1a6d83dfdc7
-- title:
--   Sheet Decomposition: sg U of iso
-- statement:
--   The Sheet Decomposition construction uses the sg U of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolFam.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolFam.lean#L14-L31

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_dc.hex_47.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInj
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
import Definitions.hex_c4.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolFam
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict
  GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas GlobalTheory.CompanionTheory.Ar.Cmp PositivityTheory.EqVol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem SheetDecomposition.sgU_of_iso {j j' N : ℕ} (s : E →+* ℂ) {G G' a : Matrix (Fin N) (Fin N) E} (ha : aᵀ * G * a.map (ccH E) = G')
    {A A' : Matrix (Fin N) (Sg j j') ℂ} {Ai : Matrix (Sg j j') (Fin N) ℂ} (hA : Aᴴ * (G.map s)ᵀ * A = sgI j j')
    (hA' : A'ᴴ * (G'.map s)ᵀ * A' = sgI j j') (hi : A * Ai = 1) : IsSgU (Ai * (a.map s * A')) := by sorry
