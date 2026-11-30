-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.exists_mul_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:06:40.603982+00:00
-- url     : https://prove2.me/submissions/7c97a5e5-eeb8-4b59-9b32-ccfbd9bc5299

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
theorem _root_.solution {A : Subalgebra ℚ Ω} {g : Ω} (hg : g ∈ A) (h0 : g ≠ 0) {s : Ω}
    (hs : s ∈ invAdj A g) : ∃ k : ℕ, s * g ^ k ∈ A := by
  induction hs using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · exact ⟨1, by rw [pow_one, inv_mul_cancel₀ h0]; exact A.one_mem⟩
    · exact ⟨0, by simpa using ha⟩
  | algebraMap r => exact ⟨0, by simpa using A.algebraMap_mem r⟩
  | add a b _ _ ha hb =>
    obtain ⟨k, hk⟩ := ha
    obtain ⟨l, hl⟩ := hb
    refine ⟨k + l, ?_⟩
    have : (a + b) * g ^ (k + l) = a * g ^ k * g ^ l + b * g ^ l * g ^ k := by ring
    rw [this]
    exact A.add_mem (A.mul_mem hk (A.pow_mem hg _)) (A.mul_mem hl (A.pow_mem hg _))
  | mul a b _ _ ha hb =>
    obtain ⟨k, hk⟩ := ha
    obtain ⟨l, hl⟩ := hb
    refine ⟨k + l, ?_⟩
    have : a * b * g ^ (k + l) = a * g ^ k * (b * g ^ l) := by ring
    rw [this]
    exact A.mul_mem hk hl
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
