-- Prove2me | Theorems.hex_30.hex_bc.Thm_GlobalTheory_Poinc_leadingTermLemmas_prod_pow_mem_mul
-- name    : GlobalTheory.Poinc.leadingTermLemmas.prod_pow_mem_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:02:58.880038+00:00
-- url     : https://prove2.me/theorems/30bc6062-72db-5618-b0a7-fe435729f5f0
-- title:
--   leading Term Lemmas: prod pow mem mul
-- statement:
--   The leading Term Lemmas construction uses the prod pow mem mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproximateSeriesLeadingTermFourierSystem.lean#L90-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApproximateSeriesLeadingTermFourierSystem.lean#L90-L101

import Mathlib
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrdGeOfForall
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruentTupleUnimodularImageOrLarge
import Definitions.hex_0f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedLatticeQuadraticSumGeDiagonal
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproximateSeriesLeadingTermFourierSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.leadingTermLemmas

theorem GlobalTheory.Poinc.leadingTermLemmas.prod_pow_mem_mul {V ι : Type} [CommRing V] [Fintype ι] (t : ι → V) (n n' : ι → ℕ) (h : ∀ i, n i ≤ n' i)
    (j : ι) (hj : n j < n' j) :
    ∏ i, t i ^ n' i ∈ Ideal.span {∏ i, t i ^ n i} * Ideal.span (Set.range t) := by sorry
