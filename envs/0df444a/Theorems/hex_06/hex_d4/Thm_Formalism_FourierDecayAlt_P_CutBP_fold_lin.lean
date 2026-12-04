-- Prove2me | Theorems.hex_06.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutBP_fold_lin
-- name    : Formalism.FourierDecayAlt.P.CutBP.fold_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:44:27.113048+00:00
-- url     : https://prove2.me/theorems/06d4c103-c579-5221-b129-01d71a206719
-- title:
--   Cut BP: fold lin
-- statement:
--   The Cut BP construction uses the fold lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolPair.lean#L55-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolPair.lean#L55-L74

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
import Definitions.hex_60.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnergyReal
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplySub
import Definitions.hex_ad.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolPair
import Theorems.hex_9f.hex_bf.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_fold_lin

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
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.fold_lin (D : B.RealPlaceData k r Wp Wq) (s a b : ℂ) : ∀ (w : List (Bool × ℝ))
    (H₁ H₂ : B.Mat k r → (Wq →L[ℂ] Wp)), B.CkOn ⊤ (B.GV k r) H₁ → B.CkOn ⊤ (B.GV k r) H₂ →
    ∀ g ∈ B.GV k r, w.foldr (CutMP.ER.opL k r s) (fun x => a • H₁ x + b • H₂ x) g =
      a • w.foldr (CutMP.ER.opL k r s) H₁ g + b • w.foldr (CutMP.ER.opL k r s) H₂ g
  := by sorry
