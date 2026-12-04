-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.coresAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:15:21.326112+00:00
-- url     : https://prove2.me/submissions/44dcbc62-4979-4765-a0ad-f8b396937573

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_3c.hex_a8.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcPropositionAlternative
import Definitions.hex_5a.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LiftsAtThickLetterType
import Definitions.hex_cd.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcSetupTheorem
import Definitions.hex_22.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLengthBoundTheorem
import Definitions.hex_64.hex_4a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CocycleClassesExponent
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe
import Definitions.hex_f3.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLenLeOneOfNoThick
import Definitions.hex_65.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_JumpsOfSurjectiveLatticeMap
import Definitions.hex_33.hex_f7.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsAdicCompleteOfIdealPowLe
import Definitions.hex_65.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcStructuresThreeHold
import Definitions.hex_f1.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbHBNonneg
import Theorems.hex_36.hex_cb.Thm_Formalism_MainNotions_LiftingTheory_gen_one_crys
import Theorems.hex_8f.hex_96.Thm_Formalism_MainNotions_LiftingTheory_lext_HExt_D
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_70.hex_52.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_split
import Theorems.hex_24.hex_33.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_DYAb_split
import Theorems.hex_3d.hex_49.Thm_Formalism_MainNotions_N_Ln17_arc_structures_hold_at
import Theorems.hex_72.hex_75.Thm_Formalism_MainNotions_N_Ln17_jumps_of_surjective_lattice_map
import Theorems.hex_a5.hex_9b.Thm_Formalism_MainNotions_N_Ln17_ptEx_at
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_59.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_UnivF_split
import Theorems.hex_5d.hex_c5.Thm_Formalism_MainNotions_UnusedSlot80_gamma_uniformizer_divisible_statement
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_33.hex_db.Thm_Formalism_WachCohomologyFacts_LaurentOrder_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Module
open Formalism.MainNotions.N.FrobeniusPowerSeries (LiftsAt InFF InLpp)
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution {CR CA CB CK : ℝ} (hU : AdmBoundsB D HW F Cm CR CA CB CK) (hJ : UsedJ D HW F)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL) (hK : CaseA K LL) (hl : 11 ≤ l)
    [NeZero (Module.finrank ℚ_[l] ↥(K0 K))] [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)] :
    CoresW ((HW l).W K 1 LL hG) CR (Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG) := by
  have h5 : 5 ≤ l := by omega
  have hpl : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have hFD : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F := hU.p9
  refine
    { l5 := by rw [hpl]; exact h5
      hO := fun x => ((D.loc l).v_O LL (x : ↥LL.1)).2 x.2
      hOv := fun x hx => ⟨⟨x, ((D.loc l).v_O LL x).1 hx⟩, rfl⟩
      inj := Subtype.val_injective
      wr := hU.a2.2.2.2.2.1 l K 1 LL hG
      H := hU.a2.2.2.2.2.2.1 l K 1 LL hG
      Tr := hU.a2.2.2.2.2.2.2.1 l K 1 LL hG
      dc := hU.a15 l K LL
      relay := hU.a11 l K LL hG hK h5
      arc := (hU.a12 l K LL hG hK h5).1
      arcL := (hU.a12 l K LL hG hK h5).2
      split := hU.a13 l K LL hG hK h5
      nn := (hU.a14 l K LL hG hK h5).1
      univ := (hU.a14 l K LL hG hK h5).2
      sat := hU.a5 l K LL hG hK h5
      satP := hU.sP l K LL hG hK h5
      kLev := hU.kLev l K LL hG hK h5
      kMod := hU.kMod l K LL hG hK h5
      r2 := hU.a9
      P2 := hU.p2 l K 1 LL hG
      P3 := hU.p3 l K 1 LL hG
      P4 := hU.p4 l K 1 LL hG
      P9 := hU.p9 l K 1 LL hG
      pi0 := (Formalism.MainNotions.UnusedSlot80.gamma_uniformizer_divisible_statement D HW F h9 l K LL hK h5) ((HW l).W K 1 LL hG).gam
      ptEx := ptEx_at D HW l K LL hG hK
      P5 := hU.p5 l K 1 LL hG
      ext := fun T hT cc hcc => Formalism.MainNotions.LiftingTheory.lext_HExt_D D HW F l K 1 LL hG
        (Formalism.MainNotions.LiftingTheory.gen_one_crys _) T cc hT hcc
      cj := hJ.a23 l K LL
      c4 := hJ.c4 l K 1 LL hG
      sec := (arc_structures_hold_at D HW F Cm hU hJ l K LL hG hK).1
      gl := (arc_structures_hold_at D HW F Cm hU hJ l K LL hG hK).2.1
      hf := (arc_structures_hold_at D HW F Cm hU hJ l K LL hG hK).2.2.1
      fl := (arc_structures_hold_at D HW F Cm hU hJ l K LL hG hK).2.2.2
      jq := (jumps_of_surjective_lattice_map D HW F hJ l K LL hG).1
      jy := (jumps_of_surjective_lattice_map D HW F hJ l K LL hG).2 }
end Formalism.MainNotions.N.Ln17
