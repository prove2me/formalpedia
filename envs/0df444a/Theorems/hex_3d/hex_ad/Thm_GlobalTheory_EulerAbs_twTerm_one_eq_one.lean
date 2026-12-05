-- Prove2me | Theorems.hex_3d.hex_ad.Thm_GlobalTheory_EulerAbs_twTerm_one_eq_one
-- name    : GlobalTheory.EulerAbs.twTerm_one_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:48:00.975331+00:00
-- url     : https://prove2.me/theorems/3dad8377-35c6-5b31-84b0-bee8b3b6dd61
-- title:
--   Euler Abs: tw Term one eq one
-- statement:
--   The Euler Abs construction uses the tw Term one eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralPointTermOneUnramified.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralPointTermOneUnramified.lean#L21-L41

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsumTwTerm
import Definitions.hex_cb.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralPointTermOneUnramified
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerAbs

theorem GlobalTheory.EulerAbs.twTerm_one_eq_one {G : Type} [Group G] [TopologicalSpace G] (θ : G →* G) (K : Subgroup G) (δ : G)
    (hθ : ∀ k ∈ K, θ k ∈ K) (hδ : δ ∈ K) (hc : cptPart (twCent θ δ) ≤ K) :
    twTerm θ K δ ((K : Set G).indicator 1) 1 = 1 := by sorry
