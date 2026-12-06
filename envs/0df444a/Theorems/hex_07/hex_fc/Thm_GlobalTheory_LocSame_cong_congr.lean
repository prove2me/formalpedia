-- Prove2me | Theorems.hex_07.hex_fc.Thm_GlobalTheory_LocSame_cong_congr
-- name    : GlobalTheory.LocSame.cong_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:45:26.190415+00:00
-- url     : https://prove2.me/theorems/07fc8371-e0aa-59e0-84a0-295545e785b1
-- title:
--   Loc Same: cong congr
-- statement:
--   The Loc Same construction uses the cong congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalTermsSameDoubleCosetSameLocalData.lean#L160-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalTermsSameDoubleCosetSameLocalData.lean#L160-L164

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_fc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatumStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
import Definitions.hex_b6.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdentificationCompatPassesToLocalCongruenceStatement
import Definitions.hex_22.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalTermsSameDoubleCosetSameLocalData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocSame
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {r : ℕ}

theorem GlobalTheory.LocSame.cong_congr (H : HermSp M V) (Λ : Submodule M.L.O V) (f : Fin (r + 1) → V)
    {f₁ f₂ : Fin (r + 1) → V} (hX : H.X f₁ = H.X f₂) (x : V) :
    Cong H Λ f f₁ x ↔ Cong H Λ f f₂ x := by sorry
