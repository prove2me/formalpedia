-- Prove2me | solution 1 for P2M_GlobalTheory_LocalBlockEntries_ptEntryL_eq__be3501649540
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:11:08.791775+00:00
-- url     : https://prove2.me/submissions/1c041f4c-bdea-4ae8-ad2a-7b2bfe59e721

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_52.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDualVectorsLocalHermitianFrame
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesRationalPointIsPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocalBlockEntries
open Formalism.L2.SG.Pf.AtPt
theorem solution {S : Type} [CommRing S] (L : List (Sˣ × ℕ+)) : ∀ i j : ℕ,
    Formalism.MainNotions.S.Loc.ptEntryL L i j = ptEntry (L.map fun b => ((b.1 : S), (b.2 : ℕ))) i j := by
  induction L with
  | nil => intro i j; rfl
  | cons b L ih =>
    intro i j
    obtain ⟨t, s⟩ := b
    simp only [Formalism.MainNotions.S.Loc.ptEntryL, List.map_cons, ptEntry]
    split_ifs <;> first | rfl | exact ih _ _
