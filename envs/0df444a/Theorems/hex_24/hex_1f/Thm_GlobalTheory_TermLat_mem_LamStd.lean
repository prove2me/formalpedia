-- Prove2me | Theorems.hex_24.hex_1f.Thm_GlobalTheory_TermLat_mem_LamStd
-- name    : GlobalTheory.TermLat.mem_LamStd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:29:23.441959+00:00
-- url     : https://prove2.me/theorems/241fb26b-04ce-51ae-8fe8-640705ad2b32
-- title:
--   Term Lat: mem Lam Std
-- statement:
--   The Term Lat construction uses the mem Lam Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermLatticeOverInnerDatumFgSpan.lean#L183-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermLatticeOverInnerDatumFgSpan.lean#L183-L186

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)

theorem GlobalTheory.TermLat.mem_LamStd {L : Submodule M.L.O (H.Wb Fr.f)} {u : V} (h1 : ∀ a, H.h u (Fr.es a) ∈ M.L.O)
    (h2 : ∀ a, H.h u (Fr.e a) ∈ M.L.O) (w : ↥(H.perp (H.X Fr.f))) (hw : (w : V) = Fr.prF u)
    (hL : H.mkW Fr.f w ∈ L) : u ∈ Fr.LamStd L := by sorry
