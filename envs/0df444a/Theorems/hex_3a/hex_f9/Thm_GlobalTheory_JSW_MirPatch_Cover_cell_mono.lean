-- Prove2me | Theorems.hex_3a.hex_f9.Thm_GlobalTheory_JSW_MirPatch_Cover_cell_mono
-- name    : GlobalTheory.JSW.MirPatch.Cover.cell_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:50:05.081751+00:00
-- url     : https://prove2.me/theorems/3af97bc4-1945-5ac4-a635-83c8624658ba
-- title:
--   Cover: cell mono
-- statement:
--   The Cover construction uses the cell mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDisjointUnipotentCellsCoverCompactMiraboli.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDisjointUnipotentCellsCoverCompactMiraboli.lean#L100-L102

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_82.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemCell
import Definitions.hex_10.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactOpenSubgroupSubsetNhdsOne
import Definitions.hex_4c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDisjointUnipotentCellsCoverCompactMiraboli
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirPatch GlobalTheory.JSW.MirPatch.Cover
open GlobalTheory.JSW GlobalTheory.JSW.MirPatch Topology
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.MirPatch.Cover.cell_mono {K K' : Subgroup (GL (Fin a) (Af E))} (h : K ≤ K') (q : GA E a) : cell K q ⊆ cell K' q := by sorry
