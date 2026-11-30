-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_StdSmoothChart_differentiableOn_eval__fa1824d5b005
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:15:25.341915+00:00
-- url     : https://prove2.me/submissions/632712ca-914a-40e0-9ec2-aa6a7e0ea015

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R ι : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
theorem _root_.solution [Fintype ι] {n : ℕ} {B : Set (Fin n → ℂ)}
    (ψ : (Fin n → ℂ) → (R →+* ℂ)) (hψ : ∀ r : R, DifferentiableOn ℂ (fun b => ψ b r) B)
    (p : MvPolynomial ι R) :
    DifferentiableOn ℂ (fun bx : (Fin n → ℂ) × (ι → ℂ) => eval₂ (ψ bx.1) bx.2 p)
      (B ×ˢ Set.univ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂_C]
    exact (hψ a).comp differentiableOn_fst (fun x hx => hx.1)
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    exact hp.mul (differentiableOn_pi.1 differentiableOn_snd i)
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
