-- Prove2me | solution 1 for GlobalTheory.PrimeAlmostAll.isUnitO_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:29:23.591507+00:00
-- url     : https://prove2.me/submissions/85a61445-6887-4b63-b231-42f4f82ed11b

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonzeroCmElementLocalUnitAlmostAllStatement
import Definitions.hex_f1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameFactorsLocalUnitsAlmostAllStatement
import Definitions.hex_bc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalModelsUnsplitAlmostAllStatement
import Definitions.hex_92.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalisedBaseFramesLeadingMinorEqStatement
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinitePlacesNotPrimeToBaseFrameInvariants
import Theorems.hex_6a.hex_47.Thm_Formalism_L2_SG_Pf_LocFacts_lf_cj_mem
import Theorems.hex_ef.hex_9d.Thm_Formalism_L2_SG_Pf_LocFacts_lf_hO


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
open GlobalTheory GlobalTheory.PrimeAlmostAll
open Formalism.MainNotions.S.LocNG
namespace GlobalTheory.PrimeAlmostAll
theorem _root_.solution {D : D7} (Z : LocDat D) (p : PlF D) {x : (D.s.atP p).Ep} (hx : IsUnitO (Z.M p) x) :
    IsUnitO (Z.M p) ((Z.M p).L.cj x) := by
  obtain ⟨hx1, x', hx', hxx⟩ := hx
  have hO := Formalism.L2.SG.Pf.LocFacts.lf_hO Z p
  have hc : ∀ y ∈ (Z.M p).L.O, (Z.M p).L.cj y ∈ (Z.M p).L.O := by
    intro y hy
    rw [Z.hcj p, hO] at *
    exact Formalism.L2.SG.Pf.LocFacts.lf_cj_mem p y hy
  refine ⟨hc x hx1, (Z.M p).L.cj x', hc x' hx', ?_⟩
  rw [← map_mul, hxx, map_one]
end GlobalTheory.PrimeAlmostAll
