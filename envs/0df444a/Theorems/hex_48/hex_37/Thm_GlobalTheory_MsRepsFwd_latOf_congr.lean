-- Prove2me | Theorems.hex_48.hex_37.Thm_GlobalTheory_MsRepsFwd_latOf_congr
-- name    : GlobalTheory.MsRepsFwd.latOf_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:12:18.330522+00:00
-- url     : https://prove2.me/theorems/4837875b-1a53-50d2-a4fb-6d23246e8c63
-- title:
--   Ms Reps Fwd: lat Of congr
-- statement:
--   The Ms Reps Fwd construction uses the lat Of congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticGroupConjRationalPrincipalCongruence.lean#L18-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticGroupConjRationalPrincipalCongruence.lean#L18-L53

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_72.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedPartsStatement
import Definitions.hex_78.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslateStatement
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_b3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogSupNormLowerBoundCmFrameNonvanishingStatement
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_f8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticGroupConjRationalPrincipalCongruence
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
open GlobalTheory GlobalTheory.MsRepsFwd

theorem GlobalTheory.MsRepsFwd.latOf_congr (F E : Type) [Field F] [NumberField F] [Field E] [CharZero E] [Algebra F E]
    (n M : ℕ) (L : Set (Fin n → E)) (g κ : Matrix (Fin n) (Fin n) (GlobalTheory.AdLat.RA F E))
    (δ : Matrix (Fin n) (Fin n) E) (hinj : Function.Injective (inclR (F := F) (E := E) (Af F)))
    (hκ : ∀ z ∈ GlobalTheory.AdLat.hat F L, ∃ y ∈ GlobalTheory.AdLat.hat F L, κ *ᵥ z - z = M • y)
    (he : δ.map (inclR (F := F) (Af F)) * g = g * κ) :
    ∀ x ∈ GlobalTheory.AdLat.latOf F g L, ∃ y ∈ GlobalTheory.AdLat.latOf F g L, δ *ᵥ x - x = M • y := by sorry
