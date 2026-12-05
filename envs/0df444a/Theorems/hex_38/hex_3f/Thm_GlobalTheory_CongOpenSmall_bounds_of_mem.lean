-- Prove2me | Theorems.hex_38.hex_3f.Thm_GlobalTheory_CongOpenSmall_bounds_of_mem
-- name    : GlobalTheory.CongOpenSmall.bounds_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:09:23.071898+00:00
-- url     : https://prove2.me/theorems/383fdf4a-1938-539f-8e96-f91a89de7445
-- title:
--   Cong Open Small: bounds of mem
-- statement:
--   The Cong Open Small construction uses the bounds of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L68-L77

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}

theorem GlobalTheory.CongOpenSmall.bounds_of_mem (t : w.adicCompletionIntegers E) (g : GL (Fin a) (w.adicCompletion E))
    (hg : g ∈ cong w a t) (i j : Fin a) :
    Valued.v ((g : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j
        - (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j) ≤ Valued.v (t : w.adicCompletion E) ∧
      Valued.v ((↑g⁻¹ : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j
        - (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j) ≤ Valued.v (t : w.adicCompletion E) := by sorry
