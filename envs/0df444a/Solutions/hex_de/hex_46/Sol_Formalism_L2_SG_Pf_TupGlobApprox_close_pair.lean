-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupGlobApprox.close_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:17:44.274627+00:00
-- url     : https://prove2.me/submissions/22ebd14b-2b7f-4df5-ae3c-823eebf75ee2

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_d6.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CloseOfTarget
import Theorems.hex_22.hex_ac.Thm_Formalism_L2_SG_Pf_TupGlobApprox_lat_sq
import Theorems.hex_6f.hex_f3.Thm_Formalism_L2_SG_Pf_TupGlobApprox_ent_bmul
import Theorems.hex_5b.hex_ec.Thm_Formalism_L2_SG_Pf_TupGlobApprox_ent_mulb
import Theorems.hex_05.hex_1d.Thm_Formalism_L2_SG_Pf_TupGlobApprox_ent_mono
import Theorems.hex_f5.hex_c6.Thm_Formalism_L2_SG_Pf_TupGlobApprox_stab_core
import Theorems.hex_46.hex_d6.Thm_Formalism_L2_SG_Pf_TupGlobApprox_fix_of
import Theorems.hex_39.hex_79.Thm_Formalism_L2_SG_Pf_TupGlobApprox_cOf_sub_one
import Theorems.hex_05.hex_44.Thm_Formalism_L2_SG_Pf_TupGlobApprox_conj_sub_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_53.hex_eb.Thm_Formalism_L2_SG_Pf_ProdEApprox_cOf_up
import Theorems.hex_59.hex_44.Thm_Formalism_L2_SG_Pf_ProdEApprox_inv_sub_one
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount
variable {K : Type*} [CommRing K] {I : Subring K} {n : ℕ}
namespace Formalism.L2.SG.Pf.TupGlobApprox
theorem _root_.solution {r : ℕ} {σ : Fin (r + 1) → Fin (r + 1)} (hσ : ∀ a, σ (σ a) = a) {ν : Fin (r + 1) → K}
    (hν : ∀ a, IsUnit (ν a)) {t c : K} (ht : t ∈ I) (hc : c ∈ I) (hbν : ∀ a, t * ν a ∈ I)
    (hbν' : ∀ a, t * Ring.inverse (ν a) ∈ I) {P P' Q Q' : Matrix (Fin (r + 1)) (Fin (r + 1)) K}
    (hPP : P * P' = 1) (hP'P : P' * P = 1) (hQQ : Q * Q' = 1) (hQ'Q : Q' * Q = 1) (bP : ∀ i j, t * P i j ∈ I)
    (bP' : ∀ i j, t * P' i j ∈ I) (bQ : ∀ i j, t * Q i j ∈ I) (bQ' : ∀ i j, t * Q' i j ∈ I) {s e : K}
    (hs : IsUnit s) {a b : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (ha : IsLo a) (hb : IsUp b)
    (hab : a * (s • (P * mono σ ν * Q) - e • Ecorner r) * b = s • (P * mono σ ν * Q) - e • Ecorner r)
    (hz : IsLo (P' * a * P)) (hw : IsUp (Q * b * Q'))
    (hcl : EntIn (lat I (t * (t * (t * (t * c))))) (P' * a * P - 1)) :
    EntIn (lat I c) (a - 1) ∧ EntIn (lat I c) (b - 1) := by
  have hzw := stab_core hs hP'P hQQ ha hb hab
  obtain ⟨hpat, h1, h2⟩ := fix_of hσ hν hw hzw
  have hz2 : EntIn (lat I (t * (t * c))) (P' * a * P - 1) := ent_mono ht (ent_mono ht hcl)
  refine ⟨?_, ?_⟩
  · rw [← conj_sub_one hPP]
    exact ent_mulb bP' (ent_bmul bP hz2)
  · have hcO := cOf_sub_one hσ hν hbν hbν' hcl
    let x : GL (Fin (r + 1)) K := ⟨cOf σ ν (P' * a * P), Q * b * Q', h1, h2⟩
    have hup := cOf_up hσ ν (P' * a * P) hz.1 hpat hν
    have hJ : ∀ u ∈ lat I (t * (t * c)), ∀ v ∈ lat I (t * (t * c)), u * v ∈ lat I (t * (t * c)) :=
      lat_sq (I.mul_mem ht (I.mul_mem ht hc))
    have hlow : ∀ i j : Fin (r + 1), (fun k : Fin (r + 1) => r - k.val) i ≤ (fun k : Fin (r + 1) => r - k.val) j →
        ((x : Matrix (Fin (r + 1)) (Fin (r + 1)) K) - 1) i j = 0 := by
      intro i j hij
      have hij' : r - i.val ≤ r - j.val := hij
      have hji : j ≤ i := by
        rw [Fin.le_iff_val_le_val]
        have := i.isLt; have := j.isLt
        omega
      rw [Matrix.sub_apply]
      rcases hji.eq_or_lt with hji | hji
      · subst hji
        rw [Matrix.one_apply_eq]
        show cOf σ ν (P' * a * P) j j - 1 = 0
        rw [hup.1 j, sub_self]
      · rw [Matrix.one_apply_ne (Fin.ne_of_gt hji)]
        show cOf σ ν (P' * a * P) i j - 0 = 0
        rw [hup.2 i j hji, sub_self]
    have hinv := (inv_sub_one (fun k : Fin (r + 1) => r - k.val) (fun i => Nat.lt_succ_of_le (Nat.sub_le r i.val)) hJ x hlow hcO).1
    have hw1 : EntIn (lat I (t * (t * c))) (Q * b * Q' - 1) := hinv
    rw [← conj_sub_one hQ'Q]
    exact ent_mulb bQ (ent_bmul bQ' hw1)
end Formalism.L2.SG.Pf.TupGlobApprox
