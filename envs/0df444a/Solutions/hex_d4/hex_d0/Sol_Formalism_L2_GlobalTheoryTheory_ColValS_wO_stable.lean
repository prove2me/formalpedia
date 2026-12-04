-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.wO_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:32:18.003063+00:00
-- url     : https://prove2.me/submissions/085baced-e108-441c-86c0-ae8fc2bf2804

import Definitions.hex_d0.hex_ad.Def_Formalism_LocalToGlobal_GlobalTheory_ElemZeroZeroMulApply
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_81.hex_00.Thm_Formalism_UG_Final_WeylGLStableLocal
import Theorems.hex_f6.hex_db.Thm_Formalism_UG_P_wlocal_map_rowAct
import Theorems.hex_d0.hex_33.Thm_Formalism_UG_P_wlocal_map_weyl
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MvPolynomial
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.GradedWeylDivisibility
section IntW
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) (w : Pl.Pl)
end IntW
section Row
variable {K : Type} [CommRing K]
end Row
section WO
variable {K : Type} [Field K] (O : Subring K)
private theorem map_subtype_mem_wO_of_mem_weyl {n : ℕ} (ν : Fin n → ℕ) (p : MvPolynomial (Fin n × Fin n) O)
    (hp : p ∈ weyl O n n le_rfl ν) : MvPolynomial.map O.subtype p ∈ wO O n ν := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨w, rfl⟩ := hq
    have e : MvPolynomial.map O.subtype (applyWord O w (hw O le_rfl ν)) =
        MvPolynomial.map (Int.castRingHom K) (applyWord ℤ w (hw ℤ le_rfl ν)) := by
      rw [← Formalism.GradedWeylDivisibility.lclosedeq_hw_map (Int.castRingHom O) le_rfl ν, Formalism.GradedWeylDivisibility.lclosedeq_applyWord_map,
        MvPolynomial.map_map, RingHom.ext_int (O.subtype.comp (Int.castRingHom O)) (Int.castRingHom K)]
    rw [e]
    unfold wO
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨w, rfl⟩, rfl⟩
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h := Submodule.smul_mem (wO O n ν) c hx
    rw [Subring.smul_def, MvPolynomial.smul_eq_C_mul] at h
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
    exact h
end WO
section Span
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) {Tau : Type} [Fintype Tau] (w : Pl.Pl) {n : ℕ}
  (lam : Tau → DomWeight n)
end Span
end Formalism.L2.GlobalTheoryTheory.ColValS
end
end

set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.GradedWeylDivisibility
variable {K : Type} [Field K] (O : Subring K)
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution [IsLocalRing O] {n : ℕ} (ν : Fin n → ℕ) (g : Matrix (Fin n) (Fin n) O) (hg : IsUnit g.det)
    {f : MvPolynomial (Fin n × Fin n) K} (hf : f ∈ wO O n ν) : rowAct K (g.map O.subtype) f ∈ wO O n ν := by
  unfold wO at hf
  induction hf using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨h, hh, rfl⟩ := hq
    have e : MvPolynomial.map (Int.castRingHom K) h =
        MvPolynomial.map O.subtype (MvPolynomial.map (Int.castRingHom O) h) := by
      rw [MvPolynomial.map_map, RingHom.ext_int (O.subtype.comp (Int.castRingHom O)) (Int.castRingHom K)]
    rw [e, ← Formalism.UG.P.wlocal_map_rowAct]
    apply map_subtype_mem_wO_of_mem_weyl
    have hw1 := Formalism.UG.P.wlocal_map_weyl (Int.castRingHom O) le_rfl ν h hh
    have hst := Formalism.UG.Final.WeylGLStableLocal O n n le_rfl ν (Matrix.nonsingInvUnit g hg)⁻¹ _ hw1
    unfold Formalism.UG.dwAct at hst
    rw [inv_inv] at hst
    exact hst
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [Subring.smul_def, map_smul]
    exact Submodule.smul_mem _ c hx
end Formalism.L2.GlobalTheoryTheory.ColValS
