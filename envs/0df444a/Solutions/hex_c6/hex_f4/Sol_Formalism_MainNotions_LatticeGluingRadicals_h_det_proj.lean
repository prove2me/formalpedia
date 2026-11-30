-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_det_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:32:24.395878+00:00
-- url     : https://prove2.me/submissions/f1b00b77-2104-41c4-a3df-e46b716a77a1

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_orth
import Theorems.hex_bd.hex_ec.Thm_Formalism_MainNotions_LatticeGluingRadicals_i_isCompl
import Theorems.hex_7a.hex_99.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_idx_pos
import Theorems.hex_15.hex_ff.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_fg_le
import Theorems.hex_5f.hex_0f.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_Comm_of_span
import Theorems.hex_7d.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_le_span
import Theorems.hex_8d.hex_b0.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_detIndexG
import Theorems.hex_a2.hex_23.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_starInt
import Theorems.hex_69.hex_a4.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_idx_congr
import Theorems.hex_3c.hex_88.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_le
import Theorems.hex_ec.hex_52.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_sup
import Theorems.hex_bd.hex_cb.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_sat_cancel
import Theorems.hex_84.hex_eb.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_latDet_sup
import Theorems.hex_2d.hex_60.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_inf
import Theorems.hex_3a.hex_5b.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_smul_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {Hs Θ : Submodule E S.V} (hΘ : Θ ≤ Hs) (ndH : Hs ⊓ orth S Hs = ⊥)
    (ndΘ : Θ ⊓ orth S Θ = ⊥)
    {L : Submodule (𝓞 E) S.V} (hfg : L.FG) (hspan : spanE S L = Hs) :
    latDet S L = latDet S (L ⊓ toO S Θ) * latDet S (h_Pr L Hs Θ) := by
  have hSpH : Hs ⊓ orth S Θ ≤ Hs := inf_le_left
  have hdisj : Θ ⊓ (Hs ⊓ orth S Θ) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    have : x ∈ Θ ⊓ orth S Θ := ⟨h1, h2.2⟩
    rwa [ndΘ] at this
  have hdisj' : (Hs ⊓ orth S Θ) ⊓ Θ = ⊥ := by rw [inf_comm]; exact hdisj
  have hsum : Θ ⊔ (Hs ⊓ orth S Θ) = Hs := by
    apply le_antisymm (sup_le hΘ hSpH)
    intro x hx
    have hc := i_isCompl Θ ndΘ
    have hx' : x ∈ Θ ⊔ orth S Θ := by rw [hc.sup_eq_top]; trivial
    obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.1 hx'
    refine Submodule.add_mem_sup ht ⟨?_, hs⟩
    have : s = (t + s) - t := by abel
    rw [this]; exact sub_mem hx (hΘ ht)
  have ho : ∀ x ∈ Θ, ∀ y ∈ Hs ⊓ orth S Θ, S.hT x y = 0 := fun x hx y hy => c_mem_orth.1 hy.2 x hx
  have ndS : (Hs ⊓ orth S Θ) ⊓ orth S (Hs ⊓ orth S Θ) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    have : x ∈ Hs ⊓ orth S Hs := by
      refine ⟨h1.1, c_mem_orth.2 fun y hy => ?_⟩
      rw [← hsum] at hy
      obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.1 hy
      rw [map_add, LinearMap.add_apply, c_mem_orth.1 h1.2 t ht, c_mem_orth.1 h2 s hs, add_zero]
    rwa [ndH] at this
  have hLH : L ≤ toO S Hs := hspan ▸ g_le_span L

  have sM : spanE S (L ⊓ toO S Θ) = Θ := h_span_inf (by rw [hspan]; exact hΘ)
  have sN : spanE S (L ⊓ toO S (Hs ⊓ orth S Θ)) = Hs ⊓ orth S Θ := h_span_inf (by rw [hspan]; exact hSpH)
  have fM : (L ⊓ toO S Θ).FG := g_fg_le hfg inf_le_left
  have fN : (L ⊓ toO S (Hs ⊓ orth S Θ)).FG := g_fg_le hfg inf_le_left
  have hNP : L ⊓ toO S (Hs ⊓ orth S Θ) ≤ h_Pr L Hs Θ := fun x hx => ⟨Submodule.mem_sup_left hx.1, hx.2⟩
  have sMN : spanE S ((L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ))) = Hs := by
    rw [h_span_sup, sM, sN, hsum]
  have hMNL : (L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ)) ≤ L := sup_le inf_le_left inf_le_left
  have cL : g_Comm L ((L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ))) :=
    g_Comm_of_span hfg (by rw [sMN, hspan])
  have sP : spanE S (h_Pr L Hs Θ) = Hs ⊓ orth S Θ :=
    le_antisymm (h_span_le inf_le_right) (by rw [← sN]; exact Submodule.span_mono hNP)
  have fP : (h_Pr L Hs Θ).FG := by
    obtain ⟨d, hd, hdL⟩ := cL
    apply Submodule.fg_of_fg_map_injective (LinearMap.lsmul (𝓞 E) S.V d) (h_smul_inj d hd)
    refine g_fg_le fN ?_
    rintro _ ⟨s, hs, rfl⟩
    show d • s ∈ L ⊓ toO S (Hs ⊓ orth S Θ)
    obtain ⟨x, hx, θ, hθ, e⟩ := Submodule.mem_sup.1 hs.1
    obtain ⟨m, hm, n, hn, e2⟩ := Submodule.mem_sup.1 (hdL x hx)
    have h1 : d • s = n := by
      apply h_sat_cancel hdisj' ((toO S (Hs ⊓ orth S Θ)).smul_mem d hs.2) hn.2 (zero_mem Θ)
        (add_mem hm.2 ((toO S Θ).smul_mem d hθ) : m + d • θ ∈ Θ)
      rw [add_zero, ← e, smul_add, ← e2]; abel
    rw [h1]; exact hn

  have j1 : g_idx L ((L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ))) =
      g_idx (L ⊔ toO S Θ) ((L ⊓ toO S (Hs ⊓ orth S Θ)) ⊔ toO S Θ) :=
    h_idx_congr le_sup_left (sup_le (le_sup_of_le_right inf_le_right) le_sup_left)
      (sup_le le_sup_left (le_sup_of_le_right le_sup_right)) (by
        rintro x ⟨h1, h2⟩
        obtain ⟨n, hn, θ, hθ, e⟩ := Submodule.mem_sup.1 h2
        have hθL : θ ∈ L := by
          have : θ = x - n := by rw [← e]; abel
          rw [this]; exact sub_mem h1 hn.1
        rw [← e, add_comm]
        exact Submodule.add_mem_sup ⟨hθL, hθ⟩ hn)
  have j2 : g_idx (h_Pr L Hs Θ) (L ⊓ toO S (Hs ⊓ orth S Θ)) =
      g_idx (L ⊔ toO S Θ) ((L ⊓ toO S (Hs ⊓ orth S Θ)) ⊔ toO S Θ) :=
    h_idx_congr inf_le_left le_sup_left (by
        refine sup_le ?_ (le_sup_of_le_right le_sup_right)
        intro x hx
        have hxH : x ∈ Θ ⊔ (Hs ⊓ orth S Θ) := by rw [hsum]; exact hLH hx
        obtain ⟨t, ht, s, hs, e⟩ := Submodule.mem_sup.1 hxH
        have hsP : s ∈ h_Pr L Hs Θ := by
          refine ⟨?_, hs⟩
          have : s = x + -t := by rw [← e]; abel
          rw [this]; exact Submodule.add_mem_sup hx (neg_mem ht : -t ∈ Θ)
        rw [← e, add_comm]
        exact Submodule.add_mem_sup hsP (Submodule.mem_sup_right ht)) (by
        rintro y ⟨h1, h2⟩
        obtain ⟨n, hn, θ, hθ, e⟩ := Submodule.mem_sup.1 h2
        have : y = n := h_sat_cancel hdisj' h1.2 hn.2 (zero_mem Θ) hθ (by rw [add_zero, e])
        rw [this]; exact hn)
  have hj : 0 < g_idx L ((L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ))) := g_idx_pos hfg cL
  have hj' : (0 : ℝ) < (g_idx L ((L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ))) : ℝ) := by exact_mod_cast hj

  have d1 : latDet S ((L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ))) =
      latDet S L * (g_idx L ((L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ))) : ℝ) :=
    g_detIndexG g_starInt L _ hMNL hfg (by rw [sMN, hspan]) (by rw [hspan]; exact ndH)
  have d2 : latDet S (L ⊓ toO S (Hs ⊓ orth S Θ)) =
      latDet S (h_Pr L Hs Θ) * (g_idx (h_Pr L Hs Θ) (L ⊓ toO S (Hs ⊓ orth S Θ)) : ℝ) :=
    g_detIndexG g_starInt _ _ hNP fP (by rw [sP, sN]) (by rw [sP]; exact ndS)
  have d3 := h_latDet_sup hdisj ho ndΘ ndS fM fN sM sN
  rw [j2, ← j1] at d2
  rw [d3, d2] at d1
  have : (latDet S (L ⊓ toO S Θ) * latDet S (h_Pr L Hs Θ)) *
      (g_idx L ((L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ))) : ℝ) =
      latDet S L * (g_idx L ((L ⊓ toO S Θ) ⊔ (L ⊓ toO S (Hs ⊓ orth S Θ))) : ℝ) := by
    rw [← d1]; ring
  exact (mul_right_cancel₀ hj'.ne' this).symm
end Formalism.MainNotions.LatticeGluingRadicals
