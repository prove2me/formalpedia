-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutBP.blockGrowthBound_apx_cutF_of_germAtPD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:46:58.331793+00:00
-- url     : https://prove2.me/submissions/eaeb3822-aab4-425d-b32b-1250540b1740

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Theorems.hex_37.hex_f1.Thm_Formalism_FourierDecayAlt_P_CutBP_cptCoef_apx
import Theorems.hex_69.hex_38.Thm_Formalism_FourierDecayAlt_P_CutBP_block_growth_bound_of_positive_germ
import Theorems.hex_5e.hex_bd.Thm_Formalism_FourierDecayAlt_P_CutBP_posAt_of_cpt
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hA : P5.ThmPActual) (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (χ : ℝ → ℝ)
    (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (K N : ℕ) (hχ : C6.IsCut0 χ)
    (hF : B.CkOn ⊤ (B.GV P.k P.r) F) (hnn : ∀ y, 0 ≤ nn y)
    (hG : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, GermAtPD p nn (apx (D.cutF p.T.base χ F ε) n) Y K N) :
    ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, TBB.BlockGrowthBound p nn (apx (D.cutF p.T.base χ F ε) n) Y K N := by
  intro ε hε n
  exact block_growth_bound_of_positive_germ p nn _ Y K N
    (posAt_of_cpt hA p nn _ Y N hnn (cptCoef_apx P p.T.base hχ hF hε n)) (hG ε hε n)
end Formalism.FourierDecayAlt.P.CutBP
