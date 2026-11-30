-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.mem_iff_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:23:23.970467+00:00
-- url     : https://prove2.me/submissions/7671d396-def4-429a-b9c4-0396e4264c50

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Theorems.hex_32.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_mem_primeUnder
import Theorems.hex_76.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_not_mem_of_isPrime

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
    (hq : q.IsPrime) (s : invAdj A g) (k : ℕ) (t : A) (ht : (s : Ω) * g ^ k = t) :
    s ∈ q ↔ t ∈ primeUnder A g q := by
  have e : (⟨t, le_invAdj A g t.2⟩ : invAdj A g) = s * (⟨g, le_invAdj A g hg⟩ : invAdj A g) ^ k :=
    Subtype.ext (by simp [ht])
  rw [mem_primeUnder, e]
  constructor
  · exact fun h => q.mul_mem_right _ h
  · intro h
    rcases hq.mem_or_mem h with h | h
    · exact h
    · exact absurd (hq.mem_of_pow_mem _ h) (not_mem_of_isPrime hg h0 hq)
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
