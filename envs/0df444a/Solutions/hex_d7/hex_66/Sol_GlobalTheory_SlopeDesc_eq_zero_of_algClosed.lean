-- Prove2me | solution 1 for GlobalTheory.SlopeDesc.eq_zero_of_algClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T13:18:40.820775+00:00
-- url     : https://prove2.me/submissions/476adbb4-9a6e-4612-a308-c3529af1c376

import Mathlib
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IoOverLeftUnique
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgClosed
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CoefChangeCompare_evR_of_map
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_c6.hex_2b.Thm_GlobalTheory_CoefChangeCompare_evR_test
import Theorems.hex_3e.hex_3e.Thm_GlobalTheory_CoefChangeCompare_frBor_map
import Theorems.hex_6e.hex_81.Thm_GlobalTheory_CoefChangeCompare_hasBC_of
import Theorems.hex_4d.hex_46.Thm_GlobalTheory_CoefChangeCompare_map_cancel
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_20.hex_a9.Thm_GlobalTheory_CompHt_secZ_eq_zero_of_genVal
import Theorems.hex_52.hex_42.Thm_GlobalTheory_FlagTan_evR_frMap
import Theorems.hex_9a.hex_79.Thm_GlobalTheory_FlagTan_exists_frMap
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_35.hex_38.Thm_GlobalTheory_ModelSum_map_cancel
import Theorems.hex_08.hex_b6.Thm_GlobalTheory_Reg_genFrEx_and_genFromTest
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.SlopeDesc
open Filter
open scoped ENNReal
open Formalism.L2.Pj NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct GlobalTheory.SecFieldChange GlobalTheory.AllWt GlobalTheory.FieldBC
  GlobalTheory.FieldBCModel GlobalTheory.CompHt GlobalTheory.FlatLine
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD HasBC map_trans evR_spec evR_not evR_test evR_of_map evR_map
  map_cancel frBor_map hasBC_of)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F)
namespace GlobalTheory.SlopeDesc
theorem _root_.solution {e : Ix Dw → ℤ} {g : Rul Xo c} (hg : g ∈ GlobalTheory.AllWt.secZ Xo c e)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (y : FrPt Xo c Ω), evR Xo c g y = 0) : g = 0 := by
  refine secZ_eq_zero_of_genVal hg fun Z => ?_
  have h0 : GenFrEx Xo c := (Reg.genFrEx_and_genFromTest E H Dw l Xo c).1
  let φ : Om Z →ₐ[c.F] AlgebraicClosure (Om Z) := IsScalarTower.toAlgHom _ _ _
  obtain ⟨z, hz⟩ := GlobalTheory.FlagTan.exists_frMap φ (genFr h0 Z)
  have := h _ z
  rw [GlobalTheory.FlagTan.evR_frMap hg.1 hz] at this
  exact (map_eq_zero φ).1 this
end GlobalTheory.SlopeDesc
