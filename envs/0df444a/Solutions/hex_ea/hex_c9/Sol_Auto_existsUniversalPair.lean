-- Prove2me | solution 1 for Auto.existsUniversalPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:02.530012+00:00
-- url     : https://prove2.me/submissions/a07de54b-28f4-4e45-8a1e-a1fe827e3e74

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_38.hex_db.Thm_Auto_aux_exists_cPair_of_profiles
public import Theorems.hex_ba.hex_ed.Thm_Auto_aux_uniPairA_smooth
public import Theorems.hex_34.hex_95.Thm_Auto_aux_uniPairB_smooth
public import Theorems.hex_d0.hex_81.Thm_Auto_aux_uniPairA_real
public import Theorems.hex_5c.hex_bb.Thm_Auto_aux_uniPairB_real
public import Theorems.hex_35.hex_b2.Thm_Auto_aux_uniPairA_support
public import Theorems.hex_c8.hex_57.Thm_Auto_aux_uniPairB_support
public import Theorems.hex_9c.hex_49.Thm_Auto_aux_uniPairA_one
public import Theorems.hex_63.hex_56.Thm_Auto_aux_uniPairB_one
public import Theorems.hex_6e.hex_d9.Thm_Auto_aux_uniPairA_even
public import Theorems.hex_47.hex_11.Thm_Auto_aux_uniPairB_even
public import Theorems.hex_1e.hex_a1.Thm_Auto_aux_uniPairA_compact
public import Theorems.hex_d5.hex_e9.Thm_Auto_aux_uniPairB_compact
public import Theorems.hex_0f.hex_ee.Thm_Auto_aux_uniPair_partition
public import Theorems.hex_d7.hex_52.Thm_Auto_aux_uniPair_profiles_deriv_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
namespace Auto
theorem _root_.solution : ∃ φ₀ φ₁ : SchwartzMap ℝ ℝ, uniPair φ₀ φ₁ := by
  exact aux_exists_cPair_of_profiles C_uniPair N_uniPair aux_uniPairA aux_uniPairB
    (by norm_num [C_uniPair])
    aux_uniPairA_compact aux_uniPairA_smooth aux_uniPairA_real aux_uniPairA_even
    aux_uniPairA_support aux_uniPairA_one
    (fun xi _ m hm =>
      (aux_uniPair_profiles_deriv_bound m (by simpa [N_uniPair] using hm) xi).1)
    aux_uniPairB_compact aux_uniPairB_smooth aux_uniPairB_real aux_uniPairB_even
    aux_uniPairB_support aux_uniPairB_one
    (fun xi _ m hm =>
      (aux_uniPair_profiles_deriv_bound m (by simpa [N_uniPair] using hm) xi).2)
    aux_uniPair_partition
end Auto
