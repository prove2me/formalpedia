-- Prove2me | solution 2 for GlobalTheory.TermLat.e_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:12:26.077589+00:00
-- url     : https://prove2.me/submissions/b54cda63-e6b6-4fb2-ab1c-aa378786d0e6

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan
import Theorems.hex_c0.hex_d4.Thm_GlobalTheory_TermLat_prF_e_self
import Theorems.hex_24.hex_1f.Thm_GlobalTheory_TermLat_mem_LamStd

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
namespace GlobalTheory.TermLat
theorem _root_.solution (L : Submodule M.L.O (H.Wb Fr.f)) (a : Fin r) : Fr.e a ∈ Fr.LamStd L :=
  mem_LamStd Fr (fun b => by rw [h_e_es]; split_ifs; exacts [M.L.O.one_mem, M.L.O.zero_mem])
    (fun b => by rw [h_e_e]; exact M.L.O.zero_mem) 0 (by rw [prF_e_self]; rfl)
    (by rw [map_zero]; exact L.zero_mem)
end GlobalTheory.TermLat
