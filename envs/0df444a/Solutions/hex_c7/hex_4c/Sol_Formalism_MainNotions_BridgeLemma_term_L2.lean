-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.term_L2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:37:19.56465+00:00
-- url     : https://prove2.me/submissions/15c92da8-0f31-4d0c-bc73-2ae0cf64106f

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_88.hex_89.Thm_Formalism_MainNotions_BridgeLemma_d_hsNormSq_nonneg
import Theorems.hex_6b.hex_54.Thm_Formalism_MainNotions_BridgeLemma_d_nV_eq
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_9d.hex_4c.Thm_Formalism_MainNotions_BridgeLemma_d_hypTT
import Theorems.hex_8b.hex_8b.Thm_Formalism_MainNotions_BridgeLemma_d_dims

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A C : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hL2 : VanishingOnXAndXPlus.L2HilbertSchmidtPointwise D large₂ C' Cl Cg cb Cu cT CT C0 A C1 C) (ha : VanishingOnXAndXPlus.PlaneWaveLetters D)
    (hb : VanishingOnXAndXPlus.PlaneWaveIsometry D large₂ C' Cl Cg cb Cu cT CT C0) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0)
    (hrel : D.s.relevant t) :
    (∏ τ, nV D (Tu D u) (Tu D u') (ZhatL (X.fl t) (X.fl' t)) τ) * aT X t ^ 2 / dimPi (hc := D.hcW) u ≤
      Y.volR t ^ 2 * (∏ τ, lossV large₂.sc.b C D.R.m (Y.W τ).z (Y.W τ).z' (Y.γ t τ) (Y.pt t τ)) *
        (∏ τ, tvPr D τ u' ^ D.R.k)⁻¹ := by
  have hrd := d_rdE_pos hH.1
  have hTT := d_hypTT hH.2.1
  have each : ∀ τ, nV D (Tu D u) (Tu D u') (ZhatL (X.fl t) (X.fl' t)) τ *
      hsNormSq ((Y.A τ).J (Y.νR t τ) (Y.γ t τ)) / (Module.finrank ℂ (Y.W τ).Wp : ℝ) ≤
      lossV large₂.sc.b C D.R.m (Y.W τ).z (Y.W τ).z' (Y.γ t τ) (Y.pt t τ) * (tvPr D τ u' ^ D.R.k)⁻¹ := by
    intro τ
    obtain ⟨r1, r2, r3⟩ := Y.rel t hG hrel τ
    rw [← d_nV_eq Y hrd t τ]
    exact hL2 τ u u' hTT Y.θ Y.θ_win (Y.W τ) (Y.goodW τ) (Y.A τ) (Y.goodS τ) (Y.deg_eq τ) (Y.γ t τ) (Y.pt t τ) r1
      (Y.θR t τ) r2 (Y.νR t τ) r3 hH
  have nn : ∀ τ, 0 ≤ nV D (Tu D u) (Tu D u') (ZhatL (X.fl t) (X.fl' t)) τ *
      hsNormSq ((Y.A τ).J (Y.νR t τ) (Y.γ t τ)) / (Module.finrank ℂ (Y.W τ).Wp : ℝ) := by
    intro τ
    have h1 : 0 ≤ nV D (Tu D u) (Tu D u') (ZhatL (X.fl t) (X.fl' t)) τ := by
      unfold nV; exact D.R.k_even.pow_nonneg _
    exact div_nonneg (mul_nonneg h1 (d_hsNormSq_nonneg _)) (Nat.cast_nonneg _)
  have P := Finset.prod_le_prod (s := Finset.univ) (fun τ _ => nn τ) (fun τ _ => each τ)
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    d_dims Y hH.1 ha hb] at P
  have e : aT X t ^ 2 = Y.volR t ^ 2 * ∏ τ, hsNormSq ((Y.A τ).J (Y.νR t τ) (Y.γ t τ)) := by
    unfold aT
    rw [Real.sq_sqrt (d_hsNormSq_nonneg _), Y.J_norm t hG hrel]
  have hv : 0 ≤ Y.volR t ^ 2 := by positivity
  have Q := mul_le_mul_of_nonneg_left P hv
  calc _ = Y.volR t ^ 2 * ((∏ τ, nV D (Tu D u) (Tu D u') (ZhatL (X.fl t) (X.fl' t)) τ) *
        (∏ τ, hsNormSq ((Y.A τ).J (Y.νR t τ) (Y.γ t τ))) / dimPi (hc := D.hcW) u) := by rw [e]; ring
    _ ≤ _ := by rw [mul_assoc]; exact Q
end Formalism.MainNotions.BridgeLemma
