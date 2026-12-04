-- Prove2me | Theorems.hex_3f.hex_b8.Thm_GlobalTheory_SemilinTransport_grp_tprod
-- name    : GlobalTheory.SemilinTransport.grp_tprod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:36:47.437795+00:00
-- url     : https://prove2.me/theorems/3fb81595-0aac-56ee-a47c-c537d3d1da1e
-- title:
--   Semilin Transport: grp tprod
-- statement:
--   The Semilin Transport construction uses the grp tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearActionDualWeylTensor.lean#L142-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearActionDualWeylTensor.lean#L142-L146

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SemilinTransport
open MvPolynomial
variable {R : Type} [CommRing R] {ι : Type} (N : ℕ) (mu : ι → ℕ → ℕ)

theorem GlobalTheory.SemilinTransport.grp_tprod [DecidableEq ι] (h : ι → GL (Fin N) R)
    (x : ∀ τ, Formalism.GradedWeylDivisibility.dualWeyl R N N (Formalism.CohomologicalDescent.LD.res N (mu τ))) :
    grp R N mu h (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R (fun τ => Formalism.UG.dualWeylRep R N N _ (h τ) (x τ)) := by sorry
