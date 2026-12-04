-- Prove2me | solution 1 for GlobalTheory.GenMass.GlueLoc.mem_of_bcP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:26:29.41209+00:00
-- url     : https://prove2.me/submissions/8252748a-3214-494b-b0eb-feb310d24934

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Definitions.hex_73.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedUnimodularLatticeIffLocalCompletions
import Theorems.hex_30.hex_01.Thm_GlobalTheory_GenMass_GlueLoc_eq_of_latP
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_72.hex_e5.Thm_Formalism_L2_Col_SameAt_sup
import Theorems.hex_2f.hex_41.Thm_Formalism_L2_SG_Pf_BBTie_latP_span
import Theorems.hex_ef.hex_c3.Thm_Formalism_L2_SG_Pf_BBTie_latP_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GenMass GlobalTheory.GenMass.GlueLoc
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
variable {D : D7} (Z : LocDat D)
namespace GlobalTheory.GenMass.GlueLoc
theorem _root_.solution {Λ : LV D} (hΛ : Λ.FG) {x : (VS D).V} (h : ∀ p, baseChange₂ D p x ∈ lattice₂ D Z.M p Λ) : x ∈ Λ := by
  have e : Λ ⊔ Submodule.span (𝓞 D.host.E) {x} = Λ := by
    refine eq_of_latP Z (hΛ.sup (Submodule.fg_span_singleton x)) hΛ fun p => ?_
    rw [BBTie.latP_sup, BBTie.latP_span, sup_eq_left, Submodule.span_le]
    rintro _ ⟨y, rfl, rfl⟩
    exact h p
  rw [← e]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
end GlobalTheory.GenMass.GlueLoc
