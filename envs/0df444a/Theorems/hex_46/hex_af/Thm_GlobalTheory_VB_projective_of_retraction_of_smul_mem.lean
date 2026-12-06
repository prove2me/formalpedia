-- Prove2me | Theorems.hex_46.hex_af.Thm_GlobalTheory_VB_projective_of_retraction_of_smul_mem
-- name    : GlobalTheory.VB.projective_of_retraction_of_smul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:07:58.03682+00:00
-- url     : https://prove2.me/theorems/46af3cbd-796c-5c4a-8bc4-d008f6552bfe
-- title:
--   VB: projective of retraction of smul mem
-- statement:
--   The VB construction uses the projective of retraction of smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SaturatedCokernelVectorBundle.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SaturatedCokernelVectorBundle.lean#L19-L38

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_d4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalks
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
import Definitions.hex_92.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SaturatedCokernelVectorBundle
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.Twist (resM germ_resM)
open GlobalTheory.QCoh (stalkLinear)
open GlobalTheory GlobalTheory.VB

theorem GlobalTheory.VB.projective_of_retraction_of_smul_mem {R M N Q : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
    [Module.Projective R M] [Module.IsTorsionFree R M] (f : N →ₗ[R] M) (ρ : M →ₗ[R] N)
    (hρ : ρ ∘ₗ f = LinearMap.id) (π : M →ₗ[R] Q) (hπ : Function.Surjective π)
    (h0 : ∀ n, π (f n) = 0) (hk : ∀ m, π m = 0 → ∃ a : R, a ≠ 0 ∧ ∃ n, f n = a • m) :
    Module.Projective R Q := by sorry
