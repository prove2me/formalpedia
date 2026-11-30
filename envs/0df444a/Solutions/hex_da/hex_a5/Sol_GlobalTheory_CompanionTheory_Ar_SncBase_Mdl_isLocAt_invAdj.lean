-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.isLocAt_invAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:31:33.40324+00:00
-- url     : https://prove2.me/submissions/2afba550-b14f-4fba-abc4-14893f1eeab3

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Theorems.hex_d4.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_exists_mul_pow_mem
import Theorems.hex_76.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_not_mem_of_isPrime
import Theorems.hex_d3.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_mem_iff_mul_pow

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
theorem _root_.solution {A : Subalgebra ℚ Ω} {g : Ω} (hg : g ∈ A) (h0 : g ≠ 0) {q : Ideal (invAdj A g)}
    (hq : q.IsPrime) {R : Subring Ω} (hR : IsLocAt A (primeUnder A g q) R) : IsLocAt (invAdj A g) q R := by
  intro a
  rw [hR a]
  constructor
  · rintro ⟨s, hs, hsa⟩
    exact ⟨⟨s, le_invAdj A g s.2⟩, hs, le_invAdj A g hsa⟩
  · rintro ⟨s, hs, hsa⟩
    obtain ⟨k, hk⟩ := exists_mul_pow_mem hg h0 s.2
    obtain ⟨l, hl⟩ := exists_mul_pow_mem hg h0 hsa
    have hsk : (⟨(s : Ω) * g ^ k, hk⟩ : A) ∉ primeUnder A g q := fun h =>
      hs ((mem_iff_mul_pow hg h0 hq s k ⟨_, hk⟩ rfl).2 h)
    have hgl : (⟨g, hg⟩ : A) ∉ primeUnder A g q := not_mem_of_isPrime hg h0 hq
    have hprime : (primeUnder A g q).IsPrime := Ideal.comap_isPrime _ _
    refine ⟨⟨(s : Ω) * g ^ k, hk⟩ * ⟨g, hg⟩ ^ l, ?_, ?_⟩
    · intro h
      rcases hprime.mem_or_mem h with h | h
      · exact hsk h
      · exact hgl (hprime.mem_of_pow_mem _ h)
    · have e : (((⟨(s : Ω) * g ^ k, hk⟩ * ⟨g, hg⟩ ^ l : A) : Ω)) * a =
          ((s : Ω) * a * g ^ l) * g ^ k := by
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
        ring
      rw [e]
      exact A.mul_mem hl (A.pow_mem hg _)
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
