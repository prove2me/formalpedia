-- Prove2me | solution 1 for GlobalTheory.Mem.RayDiscr.card_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:20:33.13372+00:00
-- url     : https://prove2.me/submissions/be924ddd-21c4-4679-8f0a-313b40cb3f9a

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_0e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipal
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_59.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemDifferentIdeal
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayDiscr
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace GlobalTheory.Mem.RayDiscr
theorem _root_.solution {G : Type} [Group G] [Finite G] (P : Ideal (𝓞 L)) [hP : P.IsPrime] (hP0 : P ≠ ⊥) {n : ℕ} (hn0 : n ≠ 0)
    (hn : (n : 𝓞 L) ∈ P) (h : ∀ g : G, g ^ (n - 1) = 1) : ((Nat.card G : ℕ) : 𝓞 L) ∉ P := by
  have : Finite (𝓞 L ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot _ hP0
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 L ⧸ P)
  have hpp : p.Prime := CharP.char_is_prime (𝓞 L ⧸ P) p
  have key : ∀ n : ℕ, (n : 𝓞 L) ∈ P ↔ p ∣ n := fun n => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero_iff _ p]
  rw [key] at hn ⊢
  intro hd
  have := Fact.mk hpp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
  have h1 : p ∣ n - 1 := hg ▸ orderOf_dvd_of_pow_eq_one (h g)
  have h2 := Nat.dvd_sub hn h1
  rw [show n - (n - 1) = 1 by omega] at h2
  exact hpp.one_lt.ne' (Nat.dvd_one.1 h2)
end GlobalTheory.Mem.RayDiscr
