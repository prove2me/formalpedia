-- Prove2me | Theorems.hex_0f.hex_e6.Thm_P2M_GlobalTheory_LocMod_LinSpace_heisO_add__fb4773949431
-- name    : P2M_GlobalTheory_LocMod_LinSpace_heisO_add__fb4773949431
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:19:15.837493+00:00
-- url     : https://prove2.me/theorems/0fe6d4ce-e2b8-5133-a224-4bd297c463c6
-- title:
--   P2 M Global Theory Loc Mod Lin Space heis O add  fb4773949431: P2 M Global Theory Loc Mod Lin Space heis O add  fb4773949431
-- statement:
--   The P2 M Global Theory Loc Mod Lin Space heis O add  fb4773949431 construction uses the P2 M Global Theory Loc Mod Lin Space heis O add  fb4773949431 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitLocalPlaceLocalModelsLinearSubspace.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitLocalPlaceLocalModelsLinearSubspace.lean#L14-L16

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_7a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLocalPlaceLocalModelsLinearSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.LinSpace
variable {D : D7}

theorem P2M_GlobalTheory_LocMod_LinSpace_heisO_add__fb4773949431 (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (u : WO S T) (f g : WO S T → ℂ) :
    heisO ψ S T u (f + g) = heisO ψ S T u f + heisO ψ S T u g := by sorry

alias «GlobalTheory».«LocMod».«LinSpace».«heisO_add'» := P2M_GlobalTheory_LocMod_LinSpace_heisO_add__fb4773949431
