-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.first_bound_of_mass_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:34:16.07813+00:00
-- url     : https://prove2.me/submissions/ae01ab38-764d-42c7-a95e-e1f734b16edf

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_3c.hex_b1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IdealsOfNormEqIndexSet
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Theorems.hex_61.hex_c7.Thm_Formalism_MainNotions_BridgeLemma_massS_eq
import Theorems.hex_5c.hex_29.Thm_Formalism_MainNotions_BridgeLemma_xi_explicit
import Theorems.hex_d2.hex_24.Thm_Formalism_MainNotions_BridgeLemma_one_le_scb
import Theorems.hex_6a.hex_49.Thm_Formalism_MainNotions_BridgeLemma_xi_factors
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c9.hex_36.Thm_Formalism_MainNotions_StandardLattice_stdForm_symm
import Theorems.hex_cd.hex_70.Thm_Formalism_MainNotions_StandardLattice_stdLat_ortho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl Cg cb Cu cT CT C0 A C₂ C : ℝ)
    (h1 : VanishingOnXAndXPlusMass.adm1 D) (hM2 : UnitaryVolumeMass.stMass2 D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C₂)
    (hC2 : C₂ ^ 2 + 1 ≤ C ^ 2) (hC : 408 ≤ C) (hCl : 1 ≤ Cl) :
    VanishingOnXAndXPlusMass.Conclusion1 D large₂ u u' C' Cl Cg cb Cu cT CT C0 A C (Real.exp 1 * Real.pi) := by
  intro hH
  have hm2 := hM2 hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -, -, -, -, -, -, -, h19, -⟩ := hH.1.1
  have hb1 := one_le_scb large₂
  have hb0 : 0 < large₂.sc.b := by linarith
  have hm1 : (1 : ℝ) ≤ (D.R.m : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (D.R.m : ℝ) := by exact_mod_cast (le_trans (by norm_num) D.R.two_le_m)
    nlinarith
  have hf0 : (0 : ℝ) ≤ (D.R.f : ℝ) := Nat.cast_nonneg _
  have hmono : (large₂.sc.b ^ (C₂ * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ C₂ ≤ (large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ C := by
    rw [← Real.rpow_mul hb0.le, ← Real.rpow_mul hb0.le]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    have : C₂ ^ 2 * ((D.R.m : ℝ) ^ 2 * D.R.f) ≤ C ^ 2 * ((D.R.m : ℝ) ^ 2 * D.R.f) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  refine ⟨fun V _ _ _ _ h L hs ho => le_trans (hm2 V h L hs ho) hmono, fun s hs hsk HH => ?_⟩
  have hx := xi_explicit D u h1 h19 s hs hsk HH C
  have hk1 : 1 ≤ D.R.k := by omega
  have hfac := xi_factors D.R.f D.R.k s hs hk1 C hC

  have hmass : massS D 2 ≤ (large₂.sc.b ^ (C₂ * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ C₂ := by
    rw [massS_eq]
    exact hm2 _ _ _ (Formalism.MainNotions.StandardLattice.stdForm_symm D.host.E 2) (Formalism.MainNotions.StandardLattice.stdLat_ortho D.host.E 2)
  have hL0 : 0 ≤ large₂.sc.L := by
    unfold Scale.L
    exact Real.rpow_nonneg (by linarith [large₂.sc.one_lt_alt]) _
  have hrd : 2 * D.host.v ≤ large₂.sc.b := by
    have e : 2 * D.host.v = D.host.rdE := by unfold Host.v; ring
    rw [e]
    have hpos : 0 < D.host.rdE := by rw [← e]; linarith
    have h2 : Real.log D.host.rdE ≤ large₂.sc.L := le_trans h11 (div_le_self hL0 hCl)
    unfold Scale.b
    exact (Real.log_le_iff_le_exp hpos).1 h2
  have hA : massS D 2 * (2 * D.host.v) ^ D.R.f ≤ Hb large₂.sc.b C D.R.m D.R.f ^ C := by
    have h3 : (2 * D.host.v) ^ D.R.f ≤ large₂.sc.b ^ (D.R.f : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith) hrd _
    calc massS D 2 * (2 * D.host.v) ^ D.R.f
        ≤ (large₂.sc.b ^ (C₂ * (D.R.m : ℝ) ^ 2 * D.R.f)) ^ C₂ * large₂.sc.b ^ (D.R.f : ℝ) :=
          mul_le_mul hmass h3 (by have : 0 ≤ 2 * D.host.v := by linarith
                                  positivity) (by positivity)
      _ = large₂.sc.b ^ (C₂ * (D.R.m : ℝ) ^ 2 * D.R.f * C₂ + D.R.f) := by
          rw [← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
      _ ≤ large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 2 * D.R.f * C) := by
          apply Real.rpow_le_rpow_of_exponent_le hb1
          have h4 : C₂ ^ 2 * (D.R.m : ℝ) ^ 2 + 1 ≤ C ^ 2 * (D.R.m : ℝ) ^ 2 := by nlinarith
          have h5 := mul_le_mul_of_nonneg_right h4 hf0
          nlinarith
      _ = Hb large₂.sc.b C D.R.m D.R.f ^ C := by
          unfold Hb
          rw [← Real.rpow_mul hb0.le]
  have hP : 0 ≤ (Real.exp 1 * Real.pi / (D.R.k * D.host.v)) ^ (D.R.k * D.R.f) := by
    have : 0 ≤ D.host.v := by linarith
    positivity
  have hv0 : 0 ≤ 2 * D.host.v := by linarith
  calc XiS D u HH C s
      ≤ (massS D 2 * (2 * D.host.v) ^ D.R.f) *
          (Real.exp (0.72 * D.R.f) * 17 ^ D.R.f * Real.sqrt (D.R.k / (2 * Real.pi)) ^ D.R.f *
            Real.pi ^ ((s - 2) * (D.R.k - s - 2) * D.R.f)) *
          (Real.exp 1 * Real.pi / (D.R.k * D.host.v)) ^ (D.R.k * D.R.f) := by
        refine le_trans hx (le_of_eq ?_); ring
    _ ≤ Hb large₂.sc.b C D.R.m D.R.f ^ C * C ^ (s * D.R.k * D.R.f) *
          (Real.exp 1 * Real.pi / (D.R.k * D.host.v)) ^ (D.R.k * D.R.f) := by
        apply mul_le_mul_of_nonneg_right _ hP
        exact mul_le_mul hA hfac (by positivity) (by unfold Hb; positivity)
end Formalism.MainNotions.BridgeLemma
