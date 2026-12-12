-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.suppOK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:42:10.523002+00:00
-- url     : https://prove2.me/submissions/3eb77ee8-d1d0-4f4e-9e40-25f9a8ab3091

import Definitions.hex_35.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PreChainLe
import Definitions.hex_2e.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembVB
import Theorems.hex_b3.hex_18.Thm_Formalism_MainNotions_Proposition5Numerics_multideg_mapDomain
import Theorems.hex_7a.hex_2d.Thm_Formalism_MainNotions_Proposition5Numerics_ml_mem_letters
import Theorems.hex_0a.hex_77.Thm_Formalism_MainNotions_Proposition5Numerics_tl_mem_letters
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_2b.Thm_Formalism_MainNotions_Proposition5Numerics_support_of_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable (p : ℕ) {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (Fr : Frames n' r) (TT : Finset (Fin n')) (L₁ L₂ N₁ G' : ℕ) (deg d : Fin n' → ℕ) (Y : ℝ)
  (cP : ℕ) {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) (dPl dNo : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ)
  (rho : TL J Dt.nL r × Fin (r + K) → ℕ) (No : MvPolynomial (TL J Dt.nL r × Fin K) O)
  (Go : MvPolynomial (ML J Dt.nL r × Fin r) O)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hM : MFH p Fr TT L₁ L₂ N₁ G' deg d Y (r + K) cP)
    (hH : MH p O Fr deg Y N₁ G' cP d Dt dPl dNo ka rho No Go) : SuppOK p O Fr Dt dNo No Go := by
  unfold MH SignedChainDegreeCondition Tied NormTest at hH
  obtain ⟨⟨⟨hJ, hnL, -⟩, -⟩, -, ⟨-, hPol, -⟩, -⟩ := hH
  have hF := hM.frames
  unfold FramesOK at hF
  have hV : Fr.Valid L₁ N₁ := hF.2.1
  have hr : 1 ≤ r := by
    have := hM.two_le_r
    omega
  unfold SuppOK
  refine ⟨?_, ?_⟩
  · intro mo hmo v hv
    unfold xiPl at hmo
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hmo)
    have hv' := Finsupp.mapDomain_support hv
    rw [Finset.mem_image] at hv'
    obtain ⟨w, -, rfl⟩ := hv'
    exact ml_mem_letters hV hr hnL w.1
  · intro mo hmo
    unfold xiNo at hmo
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hmo)
    refine ⟨?_, ?_⟩
    · intro v hv
      have hv' := Finsupp.mapDomain_support hv
      rw [Finset.mem_image] at hv'
      obtain ⟨w, -, rfl⟩ := hv'
      exact tl_mem_letters hV hr hnL w.1
    · intro i
      rw [multideg_mapDomain (tlPos Fr Dt.nL) u i]
      unfold dNoOf
      apply Finset.sum_congr rfl
      intro x _
      split_ifs
      · have hu' : u ∈ ((MvPolynomial.map (algebraMap O (KK O))) No).support := by
          rw [support_of_map]
          exact MvPolynomial.mem_support_iff.mpr hu
        unfold Pol at hPol
        rw [MvPolynomial.mem_restrictSupport_iff] at hPol
        exact hPol hu' x
      · rfl
end Formalism.MainNotions.Proposition5Numerics
