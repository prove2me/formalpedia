-- Prove2me | Theorems.hex_31.hex_d9.Thm_DiscreteGroups_sglob_DzLc_sum_unip_eq_zero
-- name    : DiscreteGroups.sglob.DzLc.sum_unip_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:09:16.602025+00:00
-- url     : https://prove2.me/theorems/31d9fc63-63ec-59ae-b9ad-b79113669453
-- title:
--   Dz Lc: sum unip eq zero
-- statement:
--   The Dz Lc construction uses the sum unip eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcFin.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcFin.lean#L50-L57

import Mathlib
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzLc
variable {g : ℕ} [Fact g.Prime]

theorem DiscreteGroups.sglob.DzLc.sum_unip_eq_zero {n a : ℕ} (τ : FDRep ℂ (Gn g n)) (hτ : IsCusp τ.character) (h0 : 0 < a) (ha : a < n) :
    ∑ u : GlobalTheory.FiniteGL.unipRadical (ZMod g) (GlobalTheory.FiniteGL.twoBlocks n a), τ.ρ (u : Gn g n) = 0 := by sorry
