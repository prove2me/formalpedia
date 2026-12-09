-- Prove2me | solution 1 for Formalism.L2.Col.mhl_intAt_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:38:43.517602+00:00
-- url     : https://prove2.me/submissions/d95df1c8-d46b-48af-bd16-83cbacfa16fe

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_79.hex_14.Thm_Formalism_L2_DIV_resS_eq_zero_iff
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {Q : Pl E} {π c : 𝓞 E} (hπ : π ∈ Q.asIdeal) (hπ0 : π ≠ 0) (hc : c ∉ Q.asIdeal)
    (hcπ : ∀ p ∈ Q.asIdeal, ∃ t : 𝓞 E, c * p = π * t) (u : E ⊗[F] Formalism.L2.Herm.Af F) :
    IntAtA Q (iA F E ((algebraMap (𝓞 E) E π)⁻¹) * u) ↔ IntAtA Q u ∧ redA Q u = 0 := by
  have hπE : (algebraMap (𝓞 E) E π) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 E) E)]
    exact hπ0
  have hinv : iA F E (algebraMap (𝓞 E) E π) * iA F E ((algebraMap (𝓞 E) E π)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hπE, map_one]
  constructor
  · rintro ⟨s, hs, hsw⟩
    have hu : iA F E (algebraMap (𝓞 E) E s) * u =
        iA F E (algebraMap (𝓞 E) E π) * (iA F E (algebraMap (𝓞 E) E s) * (iA F E ((algebraMap (𝓞 E) E π)⁻¹) * u)) := by
      rw [mul_left_comm, ← mul_assoc (iA F E (algebraMap (𝓞 E) E π)), hinv, one_mul]
    have hm : iA F E (algebraMap (𝓞 E) E s) * u ∈ Formalism.L2.Herm.intAf F E := by
      rw [hu]
      exact mul_mem (iA_mem _) hsw
    refine ⟨⟨s, hs, hm⟩, ?_⟩
    have h1 := redA_spec Q hs hm
    have h2 : resS F Q ⟨_, hm⟩ = 0 := by
      have e : (⟨_, hm⟩ : Formalism.L2.Herm.intAf F E) = Formalism.L2.DIV.oToS F E π * ⟨_, hsw⟩ := by
        apply Subtype.ext
        show iA F E (algebraMap (𝓞 E) E s) * u = iA F E (algebraMap (𝓞 E) E π) * _
        exact hu
      rw [e, map_mul, Formalism.L2.DIV.resS_oToS, Ideal.Quotient.eq_zero_iff_mem.2 hπ, zero_mul]
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_left (mk_ne_zero hs)
  · rintro ⟨⟨s, hs, hm⟩, hred⟩
    have h0 : resS F Q ⟨_, hm⟩ = 0 := by
      rw [← redA_spec Q hs hm, hred, mul_zero]
    rw [Formalism.L2.DIV.resS_eq_zero_iff] at h0
    let I : Ideal (Formalism.L2.Herm.intAf F E) :=
      Submodule.comap (LinearMap.mulLeft (Formalism.L2.Herm.intAf F E) (Formalism.L2.DIV.oToS F E c)) (Ideal.span {Formalism.L2.DIV.oToS F E π})
    have hQI : Q.asIdeal ≤ I.comap (Formalism.L2.DIV.oToS F E) := by
      intro p hp
      obtain ⟨t, ht⟩ := hcπ p hp
      rw [Ideal.mem_comap, Submodule.mem_comap, LinearMap.mulLeft_apply, ← map_mul, ht, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    have hIm : Formalism.L2.DIV.idS F Q.asIdeal ≤ I := Ideal.map_le_iff_le_comap.2 hQI
    have h1 := hIm h0
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at h1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h1
    refine ⟨c * s, fun hm' => (Q.isPrime.mem_or_mem hm').elim hc hs, ?_⟩
    have e : iA F E (algebraMap (𝓞 E) E (c * s)) * (iA F E ((algebraMap (𝓞 E) E π)⁻¹) * u) = (r : E ⊗[F] Formalism.L2.Herm.Af F) := by
      have hr' : (r : E ⊗[F] Formalism.L2.Herm.Af F) * iA F E (algebraMap (𝓞 E) E π) =
          iA F E (algebraMap (𝓞 E) E c) * (iA F E (algebraMap (𝓞 E) E s) * u) := congrArg Subtype.val hr
      calc iA F E (algebraMap (𝓞 E) E (c * s)) * (iA F E ((algebraMap (𝓞 E) E π)⁻¹) * u)
          = (iA F E (algebraMap (𝓞 E) E c) * (iA F E (algebraMap (𝓞 E) E s) * u)) * iA F E ((algebraMap (𝓞 E) E π)⁻¹) := by
            rw [map_mul, map_mul]; ring
        _ = (r : E ⊗[F] Formalism.L2.Herm.Af F) := by
            rw [← hr', mul_assoc, hinv, mul_one]
    rw [e]
    exact r.2
end Formalism.L2.Col
