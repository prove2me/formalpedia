-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFRO.good_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:01:57.078411+00:00
-- url     : https://prove2.me/submissions/ed3dc6c8-4cef-4527-b1c4-20299525513c

import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
import Theorems.hex_0b.hex_9a.Thm_Formalism_FourierDecayAlt_P_NFRO_mulZ_congr
import Theorems.hex_af.hex_49.Thm_Formalism_FourierDecayAlt_P_NFRO_mulZ_mul
import Theorems.hex_72.hex_a8.Thm_Formalism_FourierDecayAlt_P_NFRO_mulZ_add_left
import Theorems.hex_fc.hex_43.Thm_Formalism_FourierDecayAlt_P_NFRO_mulZ_add_right
import Theorems.hex_d1.hex_4c.Thm_Formalism_FourierDecayAlt_P_NFRO_wirt_mul
import Theorems.hex_be.hex_4e.Thm_Formalism_FourierDecayAlt_P_NFRO_isOpen_U
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_97.hex_6a.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_isOpen_U
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (T : Module.End ℂ (RadSp k r z z' π π')) (a b : ℂ)
variable {T a b}
namespace Formalism.FourierDecayAlt.P.NFRO
theorem _root_.solution {f g : ℂ → ℂ} (hf : Good T a b f) (hg : Good T a b g) : Good T a b (fun ζ => f ζ * g ζ) := by
  refine ⟨hf.1.mul hg.1, fun Φ Ψ h => ?_⟩
  let Ψg : RadSp k r z z' π π' := ⟨mulZ k r z z' g Φ, mulZ_mem hg.1 Φ.2⟩
  have eg : (Ψg : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' g Φ := rfl
  have h1 : (Ψ : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' f (mulZ k r z z' g Φ) := by rw [h, mulZ_mul]
  have hL : Set.EqOn (fun ζ => a * dZ (fun ζ => f ζ * g ζ) ζ + b * dZb (fun ζ => f ζ * g ζ) ζ)
      (fun ζ => f ζ * (a * dZ g ζ + b * dZb g ζ) + (a * dZ f ζ + b * dZb f ζ) * g ζ)
      {ζ | Tz k r z * Tz k r z' < Complex.normSq ζ} := by
    intro w hw
    have hfd := (hf.1.differentiableOn (by simp)).differentiableAt (isOpen_U.mem_nhds hw)
    have hgd := (hg.1.differentiableOn (by simp)).differentiableAt (isOpen_U.mem_nhds hw)
    simp only [(wirt_mul hfd hgd).1, (wirt_mul hfd hgd).2]
    ring
  rw [hf.2 Ψg Ψ h1, hg.2 Φ Ψg rfl, eg, mulZ_add_right, mulZ_mul, mulZ_mul, mulZ_mul, mulZ_congr hL,
    mulZ_add_left, add_assoc]
end Formalism.FourierDecayAlt.P.NFRO
