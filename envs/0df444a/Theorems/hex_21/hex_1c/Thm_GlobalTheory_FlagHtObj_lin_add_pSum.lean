-- Prove2me | Theorems.hex_21.hex_1c.Thm_GlobalTheory_FlagHtObj_lin_add_pSum
-- name    : GlobalTheory.FlagHtObj.lin_add_pSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:30:00.367498+00:00
-- url     : https://prove2.me/theorems/211cc8b4-4d44-58fe-babc-40580bd9e10c
-- title:
--   Flag Ht Obj: lin add p Sum
-- statement:
--   The Flag Ht Obj construction uses the lin add p Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagHeightOfHh.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagHeightOfHh.lean#L35-L44

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_15.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineSelfIntersectionZeroOfEqualStatement
import Definitions.hex_54.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineIsNefOfAntitoneStatement
import Definitions.hex_5a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLineShiftCoordinateStatement
import Definitions.hex_e0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterGrLinePermuteIndexStatement
import Definitions.hex_62.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoIntegralWeightsApproxRealStatement
import Definitions.hex_91.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationDerivativeVanishStatement
import Definitions.hex_cd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagHeightOfHh
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.FlagHtObj
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula Filter Topology

theorem GlobalTheory.FlagHtObj.lin_add_pSum {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (τ : ι) (n : ι × Fin N → ℤ) (t : ℤ) :
    lin (fun x : ι × Fin N => ((n x + if x.1 = τ then t else 0 : ℤ) : ℝ)) =
      lin (fun x => (n x : ℝ)) + C (t : ℝ) * pSum τ 1 := by sorry
