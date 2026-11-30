-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SignAntidiagonal.xi_Y_zhat_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T21:13:32.717915+00:00
-- url     : https://prove2.me/submissions/b469df1f-81a6-44f2-9c2b-8ea331766c5b

import Definitions.hex_de.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainFirstIdentity
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_51.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightDerivativeRulePsi
import Theorems.hex_7a.hex_21.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_herm_unitary
import Theorems.hex_c7.hex_cd.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_herm_bvec_eI
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_ca.hex_44.Thm_Formalism_QuantumDeterminants_hermitian_pos_facts_hold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val



set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.SignAntidiagonal
theorem _root_.solution : XiYZhat := by
  intro k r z z' g a b hg
  have hf : ∀ (w : Fin (2 * r + k + 1) → ℂ) (c : Fin r), fvec k r w c.castSucc = bvec (eI k r c) := by
    intro w c
    simp [fvec, c.isLt]
  have hZ : Zhat k r z z' g a.castSucc b.castSucc =
      herm (Hpk k r) (g *ᵥ bvec (eI k r b)) (bvec (eI k r a)) := by
    simp only [Zhat, hf]
  refine ⟨hZ.symm, ?_⟩
  obtain ⟨hH, hHH, -⟩ := Formalism.QuantumDeterminants.hermitian_pos_facts_hold k r
  have hg' : gᴴ * Hpk k r * g = Hpk k r := hg
  have hdet : IsUnit g.det := by
    have h1 : (Hpk k r).det * (Hpk k r).det = 1 := by
      rw [← Matrix.det_mul, hHH, Matrix.det_one]
    have h2 := congrArg Matrix.det hg'
    rw [Matrix.det_mul, Matrix.det_mul] at h2
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, mul_zero] at h2
    rw [← h2, mul_zero] at h1
    exact zero_ne_one h1
  have hgi : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hdet
  have hsym : ∀ v w, star (herm (Hpk k r) v w) = herm (Hpk k r) w v := by
    intro v w
    unfold herm
    first
    | (rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hH, Matrix.dotProduct_mulVec]; done)
    | (rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hH, Matrix.dotProduct_mulVec];
        exact Matrix.dotProduct_comm _ _)
    | (rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hH, Matrix.dotProduct_mulVec];
        exact (Matrix.dotProduct_comm _ _).symm)
    | (rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hH, Matrix.dotProduct_comm,
        Matrix.dotProduct_mulVec]; done)
    | (simp [Matrix.star_dotProduct, Matrix.star_mulVec, hH, Matrix.dotProduct_mulVec]; done)
  calc (g⁻¹ *ᵥ bvec (eI k r a)) (esI k r b)
      = herm (Hpk k r) (g⁻¹ *ᵥ bvec (eI k r a)) (bvec (eI k r b)) := (herm_bvec_eI _ b).symm
    _ = herm (Hpk k r) (g *ᵥ (g⁻¹ *ᵥ bvec (eI k r a))) (g *ᵥ bvec (eI k r b)) :=
        (herm_unitary g hg _ _).symm
    _ = herm (Hpk k r) (bvec (eI k r a)) (g *ᵥ bvec (eI k r b)) := by
        rw [Matrix.mulVec_mulVec, hgi, Matrix.one_mulVec]
    _ = star (herm (Hpk k r) (g *ᵥ bvec (eI k r b)) (bvec (eI k r a))) := (hsym _ _).symm
    _ = star (Zhat k r z z' g a.castSucc b.castSucc) := by rw [hZ]
end Formalism.FourierDecayAlt.P.SignAntidiagonal
