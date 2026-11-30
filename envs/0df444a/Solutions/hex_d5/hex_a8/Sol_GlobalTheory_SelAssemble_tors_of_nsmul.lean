-- Prove2me | solution 1 for GlobalTheory.SelAssemble.tors_of_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:52.698853+00:00
-- url     : https://prove2.me/submissions/6d09f9f1-1e8c-4f0c-bb3b-cd37d2990421

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerIffSelmerMatrixAtPrimes
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_33.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteOfFinite
import Definitions.hex_b6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerTheoremOfLocalComponents
import Theorems.hex_d0.hex_e5.Thm_GlobalTheory_SelAssemble_exists_pow_le_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelAssemble
open IsLocalRing
namespace GlobalTheory.SelAssemble
theorem _root_.solution (l : ℕ) [Fact l.Prime] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[l] Λ]
    [Module.Finite ℤ_[l] Λ] (B : Type) [AddCommGroup B] [Module Λ B] (hB : ∀ b : B, ∃ n : ℕ, (l ^ n) • b = 0) :
    Tors Λ B := by
  obtain ⟨e, he⟩ := exists_pow_le_map ℤ_[l] Λ
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast] at he
  intro b
  obtain ⟨n, hn⟩ := hB b
  refine ⟨e * n, fun x hx => ?_⟩
  rw [pow_mul] at hx
  have h := Ideal.pow_right_mono he n hx
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h
  obtain ⟨y, rfl⟩ := h
  rw [mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hn, smul_zero]
end GlobalTheory.SelAssemble
