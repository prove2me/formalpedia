-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.form_zero_eq_position_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:41:34.516347+00:00
-- url     : https://prove2.me/submissions/2924af4b-fb21-47a2-b220-3346899f408a

import Definitions.hex_a3.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairLevZeroIndep
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_0f.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SesquilinearLevelZeroPairing
import Theorems.hex_0b.hex_4e.Thm_Formalism_FourierDecayAlt_P_JCx2_form_zero_indep
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_2c.hex_88.Thm_Formalism_FourierDecayAlt_P_PBF_form_eq_pairS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]
  {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Mx P.k P.r → (Wp →L[ℂ] Wp)}
  {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)} {μ : MeasureTheory.Measure (Mt P.k P.r)}
  {L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r} {st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))} {l0 : ℕ}
  {K : Fin (P.r + 1) → Submodule ℂ (RadSp P.k P.r z z' π π')}
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (hThm : ThmPOn (S := S) P z z' π π' μ L st K l0) (Y₁ Y₂ : Ix S → RadSp P.k P.r z z' π π')
    (h₁ : ∀ a, Y₁ a ∈ K 0) (h₂ : ∀ a, Y₂ a ∈ K 0) : form μ 0 Y₁ Y₂ 0 = pairS (bet μ) Y₁ Y₂ := by
  rw [Formalism.FourierDecayAlt.P.JCx2.form_zero_indep μ Y₁ Y₂ 0 (fun _ => 1)]
  exact form_eq_pairS μ (K 0) _ (sesqOn_form hThm) Y₁ Y₂ h₁ h₂
end Formalism.FourierDecayAlt.P.PBF
