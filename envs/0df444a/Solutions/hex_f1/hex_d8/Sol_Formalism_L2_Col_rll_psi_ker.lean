-- Prove2me | solution 1 for Formalism.L2.Col.rll_psi_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:57:11.82047+00:00
-- url     : https://prove2.me/submissions/0487ead3-4f08-4f48-a16c-767af2dfe00a

import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Theorems.hex_fc.hex_3d.Thm_Formalism_L2_Col_rll_rho_incl_mul
import Theorems.hex_8a.hex_0e.Thm_Formalism_L2_Col_rll_rho_eq_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_f3.hex_07.Thm_Formalism_L2_Col_rll_baseKer_eq
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int
import Theorems.hex_44.hex_8f.Thm_Formalism_L2_Col_rll_mem_loc_dLat
import Theorems.hex_af.hex_82.Thm_Formalism_L2_Col_rll_p_mul_pinv
import Theorems.hex_0a.hex_15.Thm_Formalism_L2_Col_rll_pinv_mul
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution {P : Pl E} (hP : P ∈ ST) (huniq : ∀ Q ∈ ST, IsOver v Q → Q = P) (x : baseDualV hc n ST v) :
    rll_psi hc n v h P x = 0 ↔ x.1 ∈ Formalism.L2.Herm.locL v (baseKer E n ST) := by
  have hx : x.1 ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)) := by
    rw [← rll_dualV_eq hc n v h]; exact x.2
  rw [rll_mem_loc_dLat n v _ h.star_ne_zero] at hx
  rw [rll_baseKer_eq n h, rll_mem_loc_dLat n v _ (div_ne_zero h.star_ne_zero h.coe_ne_zero)]
  have e0 : ιv (star pE / pE) * x.1 (lastIdx n) = ιv pE⁻¹ * (ιv (star pE) * x.1 (lastIdx n)) := by
    rw [← mul_assoc, ← map_mul, div_eq_inv_mul]
  constructor
  · intro h0
    obtain ⟨w, hw, e⟩ := rll_rho_eq_zero v h huniq _ h0
    refine ⟨hx.1, ?_⟩
    have e' : ιv (star pE) * x.1 (lastIdx n) = ιv pE * w := e
    rw [e0, e', rll_pinv_mul v h]
    exact hw
  · rintro ⟨_, h2⟩
    have e1 : (⟨_, rll_last_mem hc n v h x⟩ : 𝒪v) =
        ⟨ιv pE * ((⟨_, h2⟩ : 𝒪v) : Rv), mul_mem (rll_incl_int v π) h2⟩ := by
      apply Subtype.ext
      show ιv (star pE) * x.1 (lastIdx n) = ιv pE * (ιv (star pE / pE) * x.1 (lastIdx n))
      rw [e0, rll_p_mul_pinv v h]
    show rll_rho v P _ = 0
    rw [e1, rll_rho_incl_mul, Ideal.Quotient.eq_zero_iff_mem.2 (h.mem hP), zero_mul]
end Formalism.L2.Col
