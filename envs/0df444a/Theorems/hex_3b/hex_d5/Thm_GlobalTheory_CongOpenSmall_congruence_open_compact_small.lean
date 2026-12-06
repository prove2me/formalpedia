-- Prove2me | Theorems.hex_3b.hex_d5.Thm_GlobalTheory_CongOpenSmall_congruence_open_compact_small
-- name    : GlobalTheory.CongOpenSmall.congruence_open_compact_small
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:09:30.595304+00:00
-- url     : https://prove2.me/theorems/3bd567e2-e6a5-5496-be93-f3cf69f24544
-- title:
--   Cong Open Small: congruence open compact small
-- statement:
--   The Cong Open Small construction uses the congruence open compact small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L242-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdicCompletionCongruenceSubgroupsOpenCompactSmal.lean#L242-L266

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.CongOpenSmall.congruence_open_compact_small : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a l : ℕ), l.Prime → (l : 𝓞 E) ∈ w.asIdeal → (∀ m : ℕ, IsOpen (((Matrix.GeneralLinearGroup.map (n := Fin a) (Ideal.Quotient.mk (Ideal.span {(l : w.adicCompletionIntegers E) ^ m}))).ker.map (Matrix.GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))) : Subgroup (GL (Fin a) (w.adicCompletion E))) : Set (GL (Fin a) (w.adicCompletion E))) ∧ IsCompact (((Matrix.GeneralLinearGroup.map (n := Fin a) (Ideal.Quotient.mk (Ideal.span {(l : w.adicCompletionIntegers E) ^ m}))).ker.map (Matrix.GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))) : Subgroup (GL (Fin a) (w.adicCompletion E))) : Set (GL (Fin a) (w.adicCompletion E)))) ∧ ∀ N ∈ nhds (1 : GL (Fin a) (w.adicCompletion E)), ∀ᶠ m : ℕ in Filter.atTop, (((Matrix.GeneralLinearGroup.map (n := Fin a) (Ideal.Quotient.mk (Ideal.span {(l : w.adicCompletionIntegers E) ^ m}))).ker.map (Matrix.GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))) : Subgroup (GL (Fin a) (w.adicCompletion E))) : Set (GL (Fin a) (w.adicCompletion E))) ⊆ N := by sorry
