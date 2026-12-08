-- Prove2me | solution 2 for GlobalTheory.RepsInj.cT_map_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:59:19.772647+00:00
-- url     : https://prove2.me/submissions/e1d7b1b5-dc65-4959-b6dc-ce72b68bb88c

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_72.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedPartsStatement
import Definitions.hex_78.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslateStatement
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_b3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundCmFrameNonvanishingStatement
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_08.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentRepresentativesInjectiveDoubleCoset
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo
open scoped ENNReal
open IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RepsInj
open Matrix GlobalTheory.AdLat GlobalTheory.UCls
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
theorem solution (R : Type) [CommRing R] [Algebra F R] (c : E →ₐ[F] E) (γ : Matrix (Fin n) (Fin n) E) :
    (Formalism.UG.cT (c : E →+* E) γ).map (inclR R) = Formalism.UG.cT (sigR R c) (γ.map (inclR R)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
