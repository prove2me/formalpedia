-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_mul_e9cf23a6149a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:32:54.281421+00:00
-- url     : https://prove2.me/submissions/e771bb7a-ac1d-4041-86ad-296704e97fd2

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Theorems.hex_6e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_mul_21358e050720
import Theorems.hex_76.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_add_082a3583d74d
import Theorems.hex_63.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_prod_pow_add_a2d201265ddb
import Theorems.hex_f4.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_cmon_mem_of_mul_8f3e727b0397
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (S : Type) [CommRing S]
variable {y S}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
namespace IsRep
theorem _root_.solution {T : Submonoid (MRingOver S ι)} {x x' : LocalizedModule T (MRingOver S ι ⧸ idealOver y S)}
    {c : ∀ k, ι k} {s s' : Ω} {a b : K → ℤ} (hx : IsRep y S T x c s a) (hx' : IsRep y S T x' c s' b) :
    IsRep y S T (x * x') c (s * s') (a + b) := by
  obtain ⟨e1, F1, ⟨d1, hF1, hd1, hv1⟩, h1, rfl⟩ := hx
  obtain ⟨e2, F2, ⟨d2, hF2, hd2, hv2⟩, h2, rfl⟩ := hx'
  have hT := cmon_mem_of_mul h1 h2
  refine ⟨e1 + e2, F1 * F2, ⟨d1 + d2, homog_mul hF1 hF2, fun k => ?_, ?_⟩, hT, ?_⟩
  · have := hd1 k
    have := hd2 k
    simp only [Pi.add_apply, Nat.cast_add]
    omega
  · rw [map_mul, hv1, hv2, prod_pow_add]
    ring
  · rw [LocalizedModule.mk_mul_mk]
    have hs : (⟨_, h1⟩ * ⟨_, h2⟩ : T) = ⟨_, hT⟩ :=
      Subtype.ext (by simp only [Submonoid.coe_mul, cmon_add, map_mul])
    rw [hs]
    congr 1
    simp only [map_mul]
end IsRep
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
