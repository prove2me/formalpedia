-- Prove2me | Theorems.hex_33.hex_49.Thm_DiscreteGroups_sglob_DzLc_res_eq
-- name    : DiscreteGroups.sglob.DzLc.res_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:50:34.320568+00:00
-- url     : https://prove2.me/theorems/3349c575-fd74-5880-82f5-7990f7ff1051
-- title:
--   Dz Lc: res eq
-- statement:
--   The Dz Lc construction uses the res eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcFin.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzLcFin.lean#L43-L48

import Mathlib
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
import Theorems.hex_e3.hex_ec.Thm_GlobalTheory_GLp_ParLabel_res_eq
import Theorems.hex_91.hex_97.Thm_GlobalTheory_GLq_Opp_res_eq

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

theorem DiscreteGroups.sglob.DzLc.res_eq {n a : ℕ} (ha : a < n) (χ : Gn g n → ℂ) :
    res a (n - a) χ 1 1 = ((g : ℂ) ^ (a * (n - a)))⁻¹ *
      ∑ u : GlobalTheory.FiniteGL.unipRadical (ZMod g) (GlobalTheory.FiniteGL.twoBlocks n a), χ (u : Gn g n) := by sorry
