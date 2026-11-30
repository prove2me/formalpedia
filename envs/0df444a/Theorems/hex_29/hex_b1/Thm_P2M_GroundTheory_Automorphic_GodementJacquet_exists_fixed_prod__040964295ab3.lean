-- Prove2me | Theorems.hex_29.hex_b1.Thm_P2M_GroundTheory_Automorphic_GodementJacquet_exists_fixed_prod__040964295ab3
-- name    : P2M_GroundTheory_Automorphic_GodementJacquet_exists_fixed_prod__040964295ab3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:33:34.739512+00:00
-- url     : https://prove2.me/theorems/29b16f18-d241-5e73-ad02-cea7a0373a29
-- title:
--   P2 M Ground Theory Automorphic Godement Jacquet exists fixed prod  040964295ab3: P2 M Ground Theory Automorphic Godement Jacquet exists fixed prod  040964295ab3
-- statement:
--   The P2 M Ground Theory Automorphic Godement Jacquet exists fixed prod  040964295ab3 construction uses the P2 M Ground Theory Automorphic Godement Jacquet exists fixed prod  040964295ab3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlock.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEBlock.lean#L108-L114

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Polynomial GJMatrix
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {m : ℕ} [NeZero m] [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin m) F × H) W}

theorem P2M_GroundTheory_Automorphic_GodementJacquet_exists_fixed_prod__040964295ab3 (hσ : IsSmooth σ) (v : W) :
    ∃ r : ℕ, ∃ K' : Subgroup H, IsCompact (K' : Set H) ∧ IsOpen (K' : Set H) ∧
      v ∈ fixedVectors σ ((congruenceSubgroup F m r).prod K') := by sorry

alias «GroundTheory».«Automorphic».«GodementJacquet».«exists_fixed_prod₀» := P2M_GroundTheory_Automorphic_GodementJacquet_exists_fixed_prod__040964295ab3
