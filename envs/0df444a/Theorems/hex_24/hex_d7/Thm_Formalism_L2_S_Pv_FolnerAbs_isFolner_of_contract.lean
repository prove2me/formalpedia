-- Prove2me | Theorems.hex_24.hex_d7.Thm_Formalism_L2_S_Pv_FolnerAbs_isFolner_of_contract
-- name    : Formalism.L2.S.Pv.FolnerAbs.isFolner_of_contract
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:31:55.464916+00:00
-- url     : https://prove2.me/theorems/24d78f89-6b3e-5418-90a9-c8cf67d6f160
-- title:
--   Folner Abs: is Folner of contract
-- statement:
--   The Folner Abs construction uses the is Folner of contract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/FolnerAbs.lean#L180-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/FolnerAbs.lean#L180-L328

import Mathlib
import Definitions.hex_cd.hex_79.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyAbs
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_44.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.FolnerAbs
open Formalism.L2.SG.Pf.EnergyAbs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem Formalism.L2.S.Pv.FolnerAbs.isFolner_of_contract {S : Set G} {μS : Measure G} (hS : IsHaarSub S μS) (C : Set G) (f : G → ℝ)
    (hf : Continuous f) (hfC : ∀ c ∈ C, ∀ x, f (c * x) = f x) (hfK : ∀ ρ : ℝ, IsCompact ({x | f x ≤ ρ} ∩ S))
    (a : G) (ha : ∀ s, s ∈ S ↔ cjB a s ∈ S)
    (hcontr : ∀ K : Set G, IsCompact K → K ⊆ S → ∀ U : Set G, IsOpen U → C ⊆ U →
      ∀ᶠ m : ℕ in atTop, ∀ k ∈ K, cjB (a ^ m) k ∈ U) :
    IsFolner S μS := by sorry
