-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.Main.pg_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:33:39.357393+00:00
-- url     : https://prove2.me/submissions/7d7262fa-89af-4a23-85ff-c84ba9afcaf9

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_b3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicExtensionExactStatement
import Definitions.hex_4a.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphismStatement
import Definitions.hex_15.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiPreservesIsomorphismStatement
import Definitions.hex_a0.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductRankZeroTrivialStatement
import Definitions.hex_27.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZeroStatement
import Definitions.hex_b5.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroLeftStatement
import Definitions.hex_27.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroRightStatement
import Definitions.hex_e5.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIsoStatement
import Definitions.hex_27.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistProductDistributesStatement
import Definitions.hex_a2.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistTwistAddStatement
import Definitions.hex_00.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiltrationStatement
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Theorems.hex_2a.hex_0f.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_ses_of_mext
import Theorems.hex_9b.hex_9d.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_phi_product_trivial_right
import Theorems.hex_a8.hex_a5.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_ses_dN
import Theorems.hex_35.hex_8b.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_giso_dN
import Theorems.hex_fe.hex_9a.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_phiN_mcast
import Theorems.hex_d7.hex_11.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_mcast_mcast
import Theorems.hex_15.hex_d2.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_ses_mcast
import Theorems.hex_90.hex_36.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_rp_shift
import Theorems.hex_f7.hex_91.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_zp_shift
import Theorems.hex_0b.hex_b5.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_top_gp
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_b0.hex_b2.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_shift
import Theorems.hex_5b.hex_89.Thm_GlobalTheory_CompanionTheory_LeibOrd_chain_top
import Theorems.hex_3e.hex_df.Thm_GlobalTheory_CompanionTheory_LeibOrd_chain_zero
import Theorems.hex_09.hex_63.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_refl
import Theorems.hex_e1.hex_9e.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_symm
import Theorems.hex_3c.hex_64.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_mcast
import Theorems.hex_6b.hex_fe.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_phiN
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_prodGPn
import Theorems.hex_cb.hex_0b.Thm_GlobalTheory_CompanionTheory_LeibOrd_isSmooth_prodPGn
import Theorems.hex_82.hex_6d.Thm_GlobalTheory_CompanionTheory_LeibOrd_miso_mcast
import Theorems.hex_5e.hex_04.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_of_mext
import Theorems.hex_37.hex_2d.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_zero_left
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NonFieldTypeVanishingAlt_NonFieldTypeVanishing_zero
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift
import Theorems.hex_94.hex_eb.Thm_P2M_GlobalTheory_CompanionTheory_LeibOrd_chain_top__efa541cbbe92
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd
open GlobalTheory.CompanionTheory.LeibOrd.Main
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibOrd.Main
theorem _root_.solution (hPsi : PsiGP k) (hPhi : PhiGP k) (hPsiPG : PsiPG k) (hPhiPG : PhiPG k) (hPhiPG0 : PhiPG0 k)
    (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    ∀ (j i t n : ℕ) (τ : MRep k i) (σ : GRep k t) (h : i + t = n + j), IsSmooth τ.ρ → IsSmooth σ.ρ →
      Chain (RP ψ τ σ j) (ZP i t j) 1 (j + 2) (dN ψ j (mcast h (prodPGn τ σ))) := by
  intro j
  induction j with
  | zero =>
    intro i t n τ σ h hτ hσ
    obtain rfl : n = i + t := by omega
    have := chain_top' (R := RP ψ τ σ 0) (Z := ZP i t 0) (a := 1) (X := dN ψ 0 (mcast h (prodPGn τ σ)))
      (Or.inl ⟨_, ⟨0, 0, i, t, rfl, rfl, rfl, rfl, rfl, giso_refl _⟩, hPsiPG i t τ σ hτ hσ⟩) 0 (by intro c; omega)
    exact this
  | succ j ih =>
    intro i t n τ σ h hτ hσ
    show Chain _ _ 1 (j + 1 + 2) (dN ψ j (phiN ψ (mcast h (prodPGn τ σ))))
    rcases i with _ | i <;> rcases t with _ | t
    · omega
    · have e : 0 + t = n + j := by omega
      have h2 : 0 + (t + 1) = (0 + t) + 1 := by omega
      have s2 : MIso (phiN ψ (mcast h (prodPGn τ σ))) (mcast e (prodGPn (psiN τ) (gres σ))) := by
        rw [phiN_mcast ψ _ h h2 e]
        exact miso_mcast e (hPhiPG0 ψ hc h1 t τ σ hσ)
      obtain ⟨e2⟩ := giso_dN ψ j s2
      refine chain_top (Y := zeroG n) (ses_zero_left e2) (top_gp hPsi hPhi ψ hc h1 τ σ e hτ hσ) ?_
      have := chain_zero (R := RP ψ τ σ (j + 1)) (Z := ZP 0 (t + 1) (j + 1)) (X := zeroG n) inferInstance (j + 1) 2
        (by intro c h3 _; unfold ZP; omega)
      rwa [show 2 + (j + 1) = j + 1 + 2 by omega] at this
    · have e : i + 0 = n + j := by omega
      have h2 : (i + 1) + 0 = (i + 0) + 1 := by omega
      have s2 : MIso (phiN ψ (mcast h (prodPGn τ σ))) (mcast e (prodPGn (phiN ψ τ) σ)) := by
        rw [phiN_mcast ψ _ h h2 e]
        exact miso_mcast e (phi_product_trivial_right ψ hc h1 τ σ h2 hτ hσ)
      have c1 := (ih i 0 n (phiN ψ τ) σ e (isSmooth_phiN ψ hτ) hσ).shift
        (R' := RP ψ τ σ (j + 1)) (Z' := ZP (i + 1) 0 (j + 1))
        (fun c A hA => rp_shift ψ τ σ A hA) (fun c hZ => zp_shift hZ)
      exact Chain.skip (by unfold ZP; omega) (giso_symm (giso_dN ψ j s2)) c1
    · have e : i + t + 1 = n + j := by omega
      have h2 : (i + 1) + (t + 1) = (i + t + 1) + 1 := by omega
      have ea : i + (t + 1) = n + j := by omega
      have eb : (i + 1) + t = n + j := by omega
      have ea' : i + (t + 1) = i + t + 1 := by omega
      have eb' : (i + 1) + t = i + t + 1 := by omega
      have hext := hPhiPG ψ hc h1 i t τ σ hτ hσ
      have ses0 := ses_mcast e (ses_of_mext hext)
      rw [mcast_mcast, mcast_mcast, ← phiN_mcast ψ _ h h2 e] at ses0
      have ses1 := ses_dN ψ hc j
        (isSmooth_mcast _ (isSmooth_prodPGn _ _)) (isSmooth_phiN ψ (isSmooth_mcast _ (isSmooth_prodPGn _ _)))
        (isSmooth_mcast _ (isSmooth_prodGPn _ _)) ses0
      have c1 := (ih i (t + 1) n (phiN ψ τ) σ ea (isSmooth_phiN ψ hτ) hσ).shift
        (R' := RP ψ τ σ (j + 1)) (Z' := ZP (i + 1) (t + 1) (j + 1))
        (fun c A hA => rp_shift ψ τ σ A hA) (fun c hZ => zp_shift hZ)
      exact chain_top ses1 (top_gp hPsi hPhi ψ hc h1 τ σ eb hτ hσ) c1
end GlobalTheory.CompanionTheory.LeibOrd.Main
