-- Prove2me | Theorems.hex_18.hex_ca.Thm_GroundTheory_Automorphic_Spherical_prod_pairs_eq_range
-- name    : GroundTheory.Automorphic.Spherical.prod_pairs_eq_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:32:53.830437+00:00
-- url     : https://prove2.me/theorems/18cac721-efbe-54ab-b7ba-2e36128f8806
-- title:
--   Spherical: prod pairs eq range
-- statement:
--   The Spherical construction uses the prod pairs eq range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L272-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldNormalization.lean#L272-L290

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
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
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.prod_pairs_eq_range (g : ℕ → ℕ → ℂ) :
    ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), g p.1 p.2 =
      ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j, g i j := by sorry
