-- Prove2me | Theorems.hex_22.hex_f1.Thm_GlobalTheory_ArchLowerBound_exists_pos_le_pn
-- name    : GlobalTheory.ArchLowerBound.exists_pos_le_pn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:40:15.4756+00:00
-- url     : https://prove2.me/theorems/22f122b5-84d3-5fd1-8405-584c604c8f4f
-- title:
--   Arch Lower Bound: exists pos le pn
-- statement:
--   The Arch Lower Bound construction uses the exists pos le pn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedSectionsMetricLowerBound.lean#L11-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratedSectionsMetricLowerBound.lean#L11-L50

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_2f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsMetricLowerBound
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_ProjVar_Var_Met_SmoothOn_mPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
set_option autoImplicit false
open GlobalTheory GlobalTheory.ArchLowerBound

theorem GlobalTheory.ArchLowerBound.exists_pos_le_pn :
    ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (D : Y.Dv) (σ : F →+* ℂ)
    (m : C.Met Y σ D), C.mSmooth Y σ D m → ∀ (k N : ℕ) (s : Fin N → Y.Fn), (∀ i, s i ∈ Y.H0 (k • D)) →
    (∀ x : Y.X, ∃ i, (k • D).GeneratesAt x (s i)) →
    ∃ c : ℝ, 0 < c ∧ ∀ z : Pts Y σ, ∃ j, c ≤ C.pn Y σ _ (C.mPow Y σ D k m) (C.cx Y σ (s j)) z := by sorry
