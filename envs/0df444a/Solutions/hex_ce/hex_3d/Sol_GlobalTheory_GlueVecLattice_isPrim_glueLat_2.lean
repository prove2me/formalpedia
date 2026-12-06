-- Prove2me | solution 2 for GlobalTheory.GlueVecLattice.isPrim_glueLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:55.589825+00:00
-- url     : https://prove2.me/submissions/bb390903-7ae3-4ccb-9c95-83ef0a5c2a08

import Mathlib
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Definitions.hex_f9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluedLatticeSelfDualPrimitiveMeet
import Theorems.hex_20.hex_79.Thm_GlobalTheory_GlueVecLattice_mem_iff_coords
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_aa.hex_34.Thm_GlobalTheory_AdIsom_cjA_inc_Tu
import Theorems.hex_27.hex_66.Thm_GlobalTheory_AdIsom_cjA_mem
import Theorems.hex_03.hex_f4.Thm_GlobalTheory_AdIsom_cjA_mem_iff
import Theorems.hex_11.hex_62.Thm_GlobalTheory_AdIsom_hA_smul_right
import Theorems.hex_f0.hex_d4.Thm_GlobalTheory_AdIsom_inc_Tu_mem
import Theorems.hex_cd.hex_0c.Thm_GlobalTheory_AdIsom_inc_inv_mul
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_AdIsom_inc_mem_hat_iff
import Theorems.hex_c2.hex_f9.Thm_GlobalTheory_AdIsom_inc_mem_iff
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_AdIsom_smul_mem_hat
import Theorems.hex_c6.hex_d8.Thm_GlobalTheory_AdIsom_vA_smul
import Theorems.hex_84.hex_4f.Thm_GlobalTheory_HeckeVal_inc_mem_iff
import Theorems.hex_82.hex_0f.Thm_GlobalTheory_Member_PrincLevel_smul_mem_hat
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_PrincInLevel_smul_mem_hat
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory GlobalTheory.GlueVecLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Y X : HSp D} {ι : X.V →ₗ[D.host.E] Y.V} {z : Y.V} {u : D.what₂.Word}
namespace GlobalTheory.GlueVecLattice
theorem _root_.solution (h : IsLine Y X ι z u) {L₀ : Lat X} (hL : Submodule.IsLattice D.host.E L₀) {x₀ : X.V}
    (hg : IsGlueVec X u L₀ (vA X x₀)) : IsPrim Y z (glueLat Y X ι z u L₀ x₀) := by
  intro a
  have e : a • z = ι 0 + a • z := by rw [map_zero, zero_add]
  rw [e, mem_iff_coords h hL, ← inc_mem_hat_iff hL, ← inc_mem_iff, ← inc_mem_iff]
  change _ ∧ vA X (0 - (a * Tu D u) • x₀) ∈ _ ↔ _
  rw [zero_sub, ← neg_smul, vA_smul, RingHom.map_neg, RingHom.map_mul]
  generalize inc D a = b
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := hg.pair _ h2
    rw [hA_smul_right, RingHom.map_neg, RingHom.map_mul, cjA_inc_Tu] at h3
    have h4 := mul_mem (cjA_mem h1) hg.norm
    rw [RingHom.map_mul, cjA_inc_Tu] at h4
    rw [← cjA_mem_iff]
    convert neg_mem (add_mem h3 h4) using 1
    linear_combination (-(cjA D b)) * inc_inv_mul u
  · intro hb
    refine ⟨mul_mem hb (inc_Tu_mem u), ?_⟩
    rw [← neg_mul, ← smul_smul]
    exact smul_mem_hat (neg_mem hb) hg.mul_mem
end GlobalTheory.GlueVecLattice
