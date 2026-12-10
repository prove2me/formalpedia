-- Prove2me | solution 1 for Formalism.L2.Ker.md_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:12:17.313064+00:00
-- url     : https://prove2.me/submissions/d8f715f7-f7ae-49df-a4b0-d2d8942cda2f

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Definitions.hex_bb.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistValueAtUniformizer
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
import Definitions.hex_f1.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HeckeCharacterCompatibleSystem
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_5d.hex_87.Def_Formalism_LocalToGlobal_Columns_DetChrJoint
import Definitions.hex_13.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures
import Theorems.hex_18.hex_ef.Thm_Formalism_L2_Ker_md_key
import Theorems.hex_2b.hex_39.Thm_Formalism_L2_Ker_md_ordE_zpow
import Theorems.hex_01.hex_93.Thm_Formalism_L2_Ker_md_val_of_ordE
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_eb.hex_36.Thm_Formalism_L2_Ker_OneAt_val_eq_one
import Theorems.hex_50.hex_21.Thm_Formalism_L2_Ker_ab_reads
import Theorems.hex_76.hex_07.Thm_Formalism_L2_Ker_local_factor_over_two
import Theorems.hex_04.hex_fe.Thm_Formalism_L2_Ker_mh_ordE_unif
import Theorems.hex_23.hex_8b.Thm_Formalism_L2_Ker_ordE_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields}
namespace Formalism.L2.Ker
theorem _root_.solution (hX : X.Ok) {A : Type} [CommGroup A] {lam : HeightOneSpectrum (𝓞 X.F) → X.Eˣ →* A} {Rm : Set (HeightOneSpectrum (𝓞 X.F))}
    (hL : LocSys lam Rm) {v : HeightOneSpectrum (𝓞 X.F)} (hv : v ∉ Rm) {P : HeightOneSpectrum (𝓞 X.E)} (hPv : P.asIdeal.under (𝓞 X.F) = v.asIdeal)
    (hne : conjPrime₂ P ≠ P) (x w : X.Eˣ) (hw : OneAt (conjPrime₂ P) (w : X.E)) (hw1 : P.valuation X.E (w : X.E) = WithZero.exp (-1 : ℤ)) :
    lam v x = lam v w ^ ordE P ((x : X.E) / star (x : X.E)) := by
  set z : X.E := (x : X.E) / star (x : X.E) with hz
  have hz0 : z ≠ 0 := div_ne_zero x.ne_zero (star_ne_zero.2 x.ne_zero)
  set n := ordE P z with hn
  have hu0 : z / (w : X.E) ^ n ≠ 0 := div_ne_zero hz0 (zpow_ne_zero _ w.ne_zero)
  obtain ⟨c, hc1, hc2⟩ := ab_reads P (conjPrime₂ P) hne.symm (Units.mk0 _ hu0)
  rw [Units.val_mk0] at hc1
  have hvu : P.valuation X.E (z / (w : X.E) ^ n) = 1 := by
    apply md_val_of_ordE P hu0
    rw [div_eq_mul_inv, ordE_mul P hz0 (inv_ne_zero (zpow_ne_zero _ w.ne_zero)), ← zpow_neg, md_ordE_zpow P,
      mh_ordE_unif (n := 1) hw1]
    omega
  have hcP : P.valuation X.E (c : X.E) = 1 := by
    have := hc1.val_eq_one
    rw [map_div₀, hvu, div_one] at this
    exact this
  have hk := md_key hX hL hPv hne x w c n hw hc2 (by
    have e : (w : X.E) ^ n * (c : X.E) / z = (c : X.E) / (z / (w : X.E) ^ n) := by
      field_simp
    rw [e]; exact hc1)
  rw [hk, hL.unr v hv c (fun P' hP' => by
    rcases local_factor_over_two X hX P P' (hP'.trans hPv.symm) with rfl | rfl
    · exact hcP
    · exact hc2.val_eq_one), mul_one]
end Formalism.L2.Ker
