-- Prove2me | Theorems.hex_11.hex_ee.Thm_GlobalTheory_DefU_AU_hasWt_ofChar_one
-- name    : GlobalTheory.DefU.AU.hasWt_ofChar_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:26:54.035393+00:00
-- url     : https://prove2.me/theorems/11ee1f3c-3aca-59fd-ab59-511d5f6c5e9a
-- title:
--   AU: has Wt of Char one
-- statement:
--   The AU construction uses the has Wt of Char one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousMapPFin.lean#L526-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousMapPFin.lean#L526-L538

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.DefU.AU

theorem GlobalTheory.DefU.AU.hasWt_ofChar_one (χ : Formalism.L2.Host.HChar E) (τ : E →+* ℂ) (lam : DomWeight 1)
    (h : ∀ x ∈ embU 1 τ, (detChar 1 χ x : ℂ) = cEmb τ x 0 0 ^ lam.w 0) : (ofChar 1 χ).HasWt τ lam := by sorry
