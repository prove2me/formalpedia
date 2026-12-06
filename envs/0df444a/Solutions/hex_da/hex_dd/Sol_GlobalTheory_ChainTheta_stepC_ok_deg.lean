-- Prove2me | solution 1 for GlobalTheory.ChainTheta.stepC_ok_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:44:18.274286+00:00
-- url     : https://prove2.me/submissions/93ec6a75-1aca-43f3-b847-9dc88beaaf2d

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_JetsAllOfColIn
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_ff.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRationalStatement
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmoothStatement
import Definitions.hex_57.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuotOfReps
import Definitions.hex_39.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChThOkOfColIn
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_ChainTheta_thDistC_add_deg
import Theorems.hex_0c.hex_4d.Thm_Formalism_DivisionValues_stepC
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_d8.hex_25.Thm_Formalism_L2_Ker_indAdd_of
import Theorems.hex_09.hex_78.Thm_Formalism_L2_Ker_indSmooth_of
import Theorems.hex_1f.hex_6a.Thm_Formalism_L2_Ker_indTieD_of_la
import Theorems.hex_99.hex_a9.Thm_Formalism_L2_Ker_modulus_pos
import Theorems.hex_c3.hex_28.Thm_Formalism_L2_Ker_muDetLaw_chain
import Theorems.hex_61.hex_9a.Thm_Formalism_L2_Ker_stepC_eq_stepT
import Theorems.hex_43.hex_ef.Thm_Formalism_L2_Ker_thDistC_cong
import Theorems.hex_27.hex_cc.Thm_Formalism_L2_Ker_thDistC_det
import Theorems.hex_9c.hex_b5.Thm_Formalism_L2_Ker_thDistC_equiv
import Theorems.hex_b7.hex_49.Thm_Formalism_L2_Ker_unitInv_rho
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_0d.hex_28.Thm_GlobalTheory_ChainTheta_latFin
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_0e.hex_b0.Thm_GlobalTheory_LatFin_latFin
import Theorems.hex_83.hex_a2.Thm_GlobalTheory_MemLoc_TAct_cong
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (degAt degNu)
open GlobalTheory GlobalTheory.ChainTheta
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (A : Amb X) (u : Pr.Word)
namespace GlobalTheory.ChainTheta
theorem _root_.solution (i : ℕ) (hi : i < R.m) (j : ℕ) (hT : 0 < Pr.T u) (hq : MuqTie Ch sel mu cst)
    (hL : A.LaHyp (R.N i) (R.N j) (Sall sel mu u)) (hE : A.ESmooth (R.N i) (R.N j))
    (hrat : ∀ N N' c x, InRange (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u) c N N' x →
      ∀ m : DVar X.Tau (R.N i) (R.N j) →₀ ℕ, (∀ τ, (degAt m τ : ℤ) = degNu (W.lamTrue u i) (nuLast W u i) τ) →
      ∃ k : X.K, A.σ₀ k = (A.chiF _ _ N N')⁻¹ * jetC A.cD (A.thInd (Sall sel mu u) N N' c x) m)
    (hR : RatStep W Ch sel mu cst A u i j) :
    ThDist.Ok (stepC W Ch sel mu cst A u i (W.lamTrue u j)) (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u)
      ((rhoVr X.emb (W.lamTrue u i)).comp (ufGL X.E (R.N i))) ((rhoVr X.emb (W.lamTrue u j)).comp (ufGL X.E (R.N j)))
      (rhoS Ch sel mu i) (rhoT Ch sel mu i) := by
  have hD := modulus_pos sel mu cst u hT
  unfold RatStep at hR
  rw [← stepC_eq_stepT W Ch sel mu cst hq A u i hi] at hR
  exact
    { cong := fun N fr N' fr' c x x' _ _ h => thDistC_cong A _ _ sel _ _ _ _ _ _ N fr N' fr' c x x' h
      add := fun N fr N' fr' c c' x hN hN' hc hc' hd hx =>
        thDistC_add_deg A _ _ _ sel _ _ _ _ _
          (indAdd_of A _ _ _ _ hD (latFin X _ _ _) (indTieD_of_la A _ _ _ _ hD hL)) (indSmooth_of A _ _ _ _ hE) hrat
          N fr N' fr' c c' x hc hc' ⟨hN, hN', Nat.mul_pos hc hc', hd, hx⟩
      equiv := thDistC_equiv A _ _ sel _ _ _ _ _ _ hD _ _ hR
      det := fun N fr N' fr' c x κ κ' _ _ =>
        thDistC_det A _ _ sel _ _ _ _ _ _ _ _ (muDetLaw_chain Ch sel mu cst i _) (muDetLaw_chain Ch sel mu cst i _)
          (unitInv_rho Ch sel mu i) N fr N' fr' c x κ κ' }
end GlobalTheory.ChainTheta
