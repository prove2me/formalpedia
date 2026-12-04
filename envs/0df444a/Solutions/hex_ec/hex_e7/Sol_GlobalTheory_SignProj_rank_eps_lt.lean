-- Prove2me | solution 1 for GlobalTheory.SignProj.rank_eps_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:25:05.723586+00:00
-- url     : https://prove2.me/submissions/f94fce02-a6fe-42c2-a08e-144db25407f8

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_f8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIdempotentSplitting
import Theorems.hex_f7.hex_05.Thm_GlobalTheory_SignProj_proj_f_eq_zero
import Theorems.hex_91.hex_54.Thm_GlobalTheory_SignProj_proj_e_eq_zero
import Theorems.hex_c4.hex_68.Thm_GlobalTheory_SignProj_e_ne_zero
import Theorems.hex_74.hex_ea.Thm_GlobalTheory_SignProj_f_ne_zero
import Theorems.hex_b3.hex_cf.Thm_GlobalTheory_SignProj_exists_ne
import Theorems.hex_fe.hex_d3.Thm_GlobalTheory_SignProj_rank_eps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SignProj
open Formalism.BasicNotions GlobalTheory.Cusp GlobalTheory.TruncKer GlobalTheory.Chamber
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {V : HSpace E}
variable (Φ : WittFrame V) (u : SV (wittIndex V))
namespace GlobalTheory.SignProj
theorem _root_.solution (hu : u ≠ 0) : (eps Φ u).rank < V.rank := by
  rw [rank_eps, ← V.rank_eq]
  refine Submodule.finrank_lt fun h => ?_
  have hinj : Function.Injective (proj Φ u) :=
    LinearMap.injective_iff_surjective.2 (LinearMap.range_eq_top.1 h)
  obtain ⟨i, hi | hi⟩ := exists_ne u hu
  · exact f_ne_zero Φ i (hinj (by rw [proj_f_eq_zero Φ u hi, map_zero]))
  · exact e_ne_zero Φ i (hinj (by rw [proj_e_eq_zero Φ u hi, map_zero]))
end GlobalTheory.SignProj
