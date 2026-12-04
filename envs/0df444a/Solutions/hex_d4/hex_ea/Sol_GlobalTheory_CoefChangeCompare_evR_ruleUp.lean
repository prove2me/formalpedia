-- Prove2me | solution 1 for GlobalTheory.CoefChangeCompare.evR_ruleUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:01:26.501997+00:00
-- url     : https://prove2.me/submissions/dfb40910-67b7-4233-9a2e-9232359566e3

import Mathlib
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_13.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ComplexResidueRing
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_0d.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_FrameRingGlRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChangeStatement
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefChangeTypingsEquivOfValueWD
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_de.hex_86.Thm_GlobalTheory_CoefChangeCompare_frMap_down
import Theorems.hex_62.hex_25.Thm_GlobalTheory_CoefChangeCompare_fromT_down_test
import Theorems.hex_83.hex_e6.Thm_GlobalTheory_CoefChangeCompare_fromT_down_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.CoefChangeCompare
open Formalism.L2.Pj Formalism.L2.PjFree NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.ComplexResidueRing TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c c' : Coeff l}
variable (hle : c.F ≤ c'.F)
namespace GlobalTheory.CoefChangeCompare
theorem _root_.solution (hWD : ValueWD Xo c) (hBC : HasBC Xo c) {f : Rul Xo c} (hf : Natural c f) {S : Type} [CommRing S]
    [Algebra c'.F S] (y : FrPt Xo c' S) : evR Xo c' (ruleUp hle f) y = unRes (evR Xo c f (ptDown hle y)) := by
  by_cases hy : FromT y
  · obtain ⟨q, φ, y₀, h, e⟩ := evR_spec hy
    rw [e, evR_map hWD hf (fromT_down_test hle hBC q y₀) ((frMap_down hle φ y₀ y).2 h)]
    rfl
  · rw [evR_not hy, evR_not (fun h => hy ((fromT_down_iff hle hBC y).1 h)), map_zero]
end GlobalTheory.CoefChangeCompare
