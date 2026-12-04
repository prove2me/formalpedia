-- Prove2me | Theorems.hex_13.hex_18.Thm_Formalism_L2_SG_Pf_AllRowsPCount_sum_supp
-- name    : Formalism.L2.SG.Pf.AllRowsPCount.sum_supp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:55:26.277372+00:00
-- url     : https://prove2.me/theorems/13188efe-638b-5fd2-91b1-dc26571a5d33
-- title:
--   All Rows PCount: sum supp
-- statement:
--   The All Rows PCount construction uses the sum supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L530-L534
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsPCount.lean#L530-L534

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]

theorem Formalism.L2.SG.Pf.AllRowsPCount.sum_supp {κ : Type} (T : Finset κ) {H : Subgroup (∀ i, G i)} (A : κ → MonoidAlgebra ℂ (∀ i, G i))
    (hA : ∀ t, ∀ γ, (A t).coeff γ ≠ 0 → γ ∈ H) (γ : ∀ i, G i) (h : (∑ t ∈ T, A t).coeff γ ≠ 0) : γ ∈ H := by sorry
