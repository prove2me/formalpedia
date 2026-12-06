-- Prove2me | Theorems.hex_3e.hex_82.Thm_GlobalTheory_EisUnfold_hasSum_term
-- name    : GlobalTheory.EisUnfold.hasSum_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:34:31.351031+00:00
-- url     : https://prove2.me/theorems/3e8244bc-ee9f-543a-b031-5b2f41d7f90b
-- title:
--   Eis Unfold: has Sum term
-- statement:
--   The Eis Unfold construction uses the has Sum term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VecLineOneLeVecLine.lean#L176-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VecLineOneLeVecLine.lean#L176-L191

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinResidueHolomorphicRegion
import Definitions.hex_e2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightInvariantUnderStabilizer
import Definitions.hex_4c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSettingHeightContinuous
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_c1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecLineOneLeVecLine
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisUnfold
open GlobalTheory.EisMidHt (adVec)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}

theorem GlobalTheory.EisUnfold.hasSum_term {r : ℕ} {X : Matrix (Fin n) (Fin (r + 1)) E} {h : GAd σ J → ℝ} {Eis : ℂ → GAd σ J → ℂ}
    (hE : IsSerG σ J (col0 X) h Eis) {s : ℂ} (hs : ((n : ℝ) - 1) / 2 < s.re) (g : GAd σ J) :
    HasSum (fun q : Lines σ J X => term X h (s + ((n : ℂ) - 1) / 2) q g) (Eis s g) := by sorry
