-- Prove2me | solution 1 for Formalism.L2.Col.vl_mem_span_intW_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:23:02.405863+00:00
-- url     : https://prove2.me/submissions/69247695-3441-42ed-9c1d-f8bddbff3d48

import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_47.Thm_Formalism_L2_Col_vl_inv_mem_intW
import Theorems.hex_52.hex_02.Thm_Formalism_L2_Col_vl_mem_intW_iff
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP
import Theorems.hex_5b.hex_97.Thm_Formalism_L2_DIV_lc_mul_notMem
import Theorems.hex_24.hex_ea.Thm_Formalism_L2_DIV_lc_ne_zero_of_notMem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {K : Type} [Field K] [NumberField K] (Pl : Rows.Places K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 K))
  (hval : ∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
  {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
include hval
namespace Formalism.L2.Col
theorem _root_.solution (w : Pl.Pl) (A : Submodule (𝓞 K) V) (x : V) :
    x ∈ Submodule.span (intW Pl w) (A : Set V) ↔ x ∈ localization₂ (pw w).asIdeal A := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact lc_le_locP _ _ hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul r y _ hy =>
      obtain ⟨s, hs, hsy⟩ := hy
      obtain ⟨t, ht, hta⟩ := (vl_mem_intW_iff Pl pw hval w (r : K)).1 r.2
      obtain ⟨a, ha⟩ := Submodule.mem_one.1 hta
      refine ⟨t * s, lc_mul_notMem (pw w) ht hs, ?_⟩
      have e : (t * s) • (r • y) = a • (s • y) := by
        rw [Subring.smul_def, ← algebraMap_smul K (t * s), ← algebraMap_smul K a, ← algebraMap_smul K s, smul_smul, smul_smul,
          ha, Algebra.smul_def, map_mul]
        congr 1
        ring
      rw [e]
      exact A.smul_mem _ hsy
  · rintro ⟨t, ht, htx⟩
    have h0 : algebraMap (𝓞 K) K t ≠ 0 := by
      intro h
      exact lc_ne_zero_of_notMem (pw w) ht (by exact_mod_cast (FaithfulSMul.algebraMap_injective (𝓞 K) K) (h.trans (map_zero _).symm))
    have e : x = (⟨_, vl_inv_mem_intW Pl pw hval w ht⟩ : intW Pl w) • (t • x) := by
      rw [Subring.smul_def, ← algebraMap_smul K t, smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span htx)
end Formalism.L2.Col
