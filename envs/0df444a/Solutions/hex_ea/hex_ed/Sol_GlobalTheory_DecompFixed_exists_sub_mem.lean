-- Prove2me | solution 1 for GlobalTheory.DecompFixed.exists_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:43:36.898187+00:00
-- url     : https://prove2.me/submissions/bf1204ab-7656-4eca-bb4a-c86dfa9ab80d

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure
import Theorems.hex_4d.hex_9a.Thm_GlobalTheory_DecompFixed_orbitSum_smul
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DecompFixed
open Pointwise IsLocalRing
variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [Finite G]
  [MulSemiringAction G B] [SMulCommClass G A B]
namespace GlobalTheory.DecompFixed
theorem _root_.solution [Algebra.IsInvariant A B G] (q : Ideal B) [q.IsMaximal] (u : B)
    (hu : ∀ g : G, g • q = q → g • u = u) (hu1 : u - 1 ∈ q)
    (hu2 : ∀ g : G, g • q ≠ q → g • u ∈ q)
    (x : B) (hx : ∀ g : G, g • q = q → g • x = x) : ∃ a : A, x - algebraMap A B a ∈ q := by
  classical
  cases nonempty_fintype G
  have hwfix : ∀ g : G, g • q = q → g • (u * x) = u * x := fun g hg => by
    rw [smul_mul', hu g hg, hx g hg]
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) _
    (fun g => orbitSum_smul (u * x) g)
  refine ⟨a, ?_⟩
  rw [ha]
  have hwO : u * x ∈ Finset.univ.image (fun h : G => h • (u * x)) :=
    Finset.mem_image.2 ⟨1, Finset.mem_univ _, one_smul _ _⟩
  rw [← Finset.add_sum_erase _ (fun z => z) hwO]
  have h1 : x - u * x ∈ q := by
    have : x - u * x = -((u - 1) * x) := by ring
    rw [this]; exact q.neg_mem (q.mul_mem_right _ hu1)
  have h2 : ∑ z ∈ (Finset.univ.image (fun h : G => h • (u * x))).erase (u * x), z ∈ q := by
    refine Ideal.sum_mem _ (fun z hz => ?_)
    obtain ⟨hzw, hzO⟩ := Finset.mem_erase.1 hz
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hzO
    by_cases hg : g • q = q
    · exact absurd (hwfix g hg) hzw
    · rw [smul_mul']; exact q.mul_mem_right _ (hu2 g hg)
  have : x - (u * x + ∑ z ∈ (Finset.univ.image (fun h : G => h • (u * x))).erase (u * x), z) =
      (x - u * x) - ∑ z ∈ (Finset.univ.image (fun h : G => h • (u * x))).erase (u * x), z := by
    ring
  rw [this]; exact q.sub_mem h1 h2
end GlobalTheory.DecompFixed
