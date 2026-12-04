-- Prove2me | Theorems.hex_06.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBF_dk_radial
-- name    : Formalism.FourierDecayAlt.P.PBF.dk_radial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:16:46.301675+00:00
-- url     : https://prove2.me/theorems/06a52d10-2d48-5322-967c-0ce4a48d4c06
-- title:
--   PBF: dk radial
-- statement:
--   The PBF construction uses the dk radial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SesquilinearLevelZeroPairing.lean#L205-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SesquilinearLevelZeroPairing.lean#L205-L277

import Definitions.hex_a3.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairLevZeroIndep
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_0f.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SesquilinearLevelZeroPairing
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod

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

theorem Formalism.FourierDecayAlt.P.PBF.dk_radial {X : ActualOps P.k P.r z z' π π'} (hD : IsData P z z' π π' X μ L st l0)
    (hThm : ThmPOn (S := S) P z z' π π' μ L st K l0) (Pts : Set ℝ)
    (hPts : ∀ Y ∈ Pts, ∃ s0 : S, WordOK P z z' π π' st l0 [(⟨true, s0, (Y : ℂ)⟩ : Letter ℂ S)])
    (w Lw : List (Letter ℂ S)) (hDK : FormPairingAction.DKHyp (M.qC P) w Lw)
    (hOK1 : WordOK P z z' π π' st l0 (Lw ++ w)) (hOK2 : WordOK P z z' π π' st l0 (Lw.map dl ++ w))
    (hP1 : ∀ l ∈ Lw ++ w, ∃ Y ∈ Pts, l.pt = (Y : ℂ)) (hP2 : ∀ l ∈ Lw, ∃ Y ∈ Pts, l.pt + 1 = (Y : ℂ))
    (X₁ X₂ : Ix S → RadSp P.k P.r z z' π π') (h1 : ∀ e, X₁ e ∈ Ucls (K 0) (Gen L st Pts))
    (h2 : ∀ e, X₂ e ∈ Ucls (K 0) (Gen L st Pts)) :
    (form μ 0 (P5.act (RRi L st 0 (Lw ++ w)) X₁) X₁ 0).im = 0 ∧
    0 ≤ (form μ 0 (P5.act (RRi L st 0 (Lw ++ w)) X₁) X₁ 0).re ∧
    (form μ 0 (P5.act (RRi L st 0 (Lw.map dl ++ w)) X₂) X₂ 0).im = 0 ∧
    0 ≤ (form μ 0 (P5.act (RRi L st 0 (Lw.map dl ++ w)) X₂) X₂ 0).re ∧
    ‖pairS (bet μ) (actP (JL Lw * RRw (QQi L st 0) w) X₁) X₂‖ ^ 2 ≤
      (form μ 0 (P5.act (RRi L st 0 (Lw ++ w)) X₁) X₁ 0 *
        form μ 0 (P5.act (RRi L st 0 (Lw.map dl ++ w)) X₂) X₂ 0 /
        (Lw.map fun l => qw (M.qC P) w l.pt).prod).re := by sorry
