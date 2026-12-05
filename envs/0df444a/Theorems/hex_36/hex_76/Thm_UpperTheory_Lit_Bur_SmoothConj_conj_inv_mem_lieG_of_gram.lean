-- Prove2me | Theorems.hex_36.hex_76.Thm_UpperTheory_Lit_Bur_SmoothConj_conj_inv_mem_lieG_of_gram
-- name    : UpperTheory.Lit.Bur.SmoothConj.conj_inv_mem_lieG_of_gram
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:43:29.01017+00:00
-- url     : https://prove2.me/theorems/36765b76-5608-54b5-b9d9-20592d9b9e8c
-- title:
--   Smooth Conj: conj inv mem lie G of gram
-- statement:
--   The Smooth Conj construction uses the conj inv mem lie G of gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SmoothVecConjugateUnitaryGroupIff.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SmoothVecConjugateUnitaryGroupIff.lean#L46-L57

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_13.hex_b0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SmoothVecConjugateUnitaryGroupIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open scoped ContDiff
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.SmoothConj
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem UpperTheory.Lit.Bur.SmoothConj.conj_inv_mem_lieG_of_gram {J G Q Qi Y : Matrix (Fin n) (Fin n) ℂ} (h1 : Q * Qi = 1)
    (hg : Qᴴ * J * Q = G) (hY : Y ∈ lieG J) : Qi * Y * Q ∈ lieG G := by sorry
