-- Prove2me | Theorems.hex_3e.hex_fe.Thm_GlobalTheory_JSW_MirPatch_Cover_isClosed_Zset
-- name    : GlobalTheory.JSW.MirPatch.Cover.isClosed_Zset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:50:43.855795+00:00
-- url     : https://prove2.me/theorems/3efe182b-997b-50f5-9623-05774e588657
-- title:
--   Cover: is Closed Zset
-- statement:
--   The Cover construction uses the is Closed Zset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDisjointUnipotentCellsCoverCompactMiraboli.lean#L150-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDisjointUnipotentCellsCoverCompactMiraboli.lean#L150-L168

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
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.JSW.MirPatch.Cover.isClosed_Zset (S : Finset (HeightOneSpectrum (𝓞 E))) (m : ℕ) : IsClosed (Zset E S m) := by sorry
