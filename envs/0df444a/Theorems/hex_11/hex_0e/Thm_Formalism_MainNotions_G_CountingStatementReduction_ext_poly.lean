-- Prove2me | Theorems.hex_11.hex_0e.Thm_Formalism_MainNotions_G_CountingStatementReduction_ext_poly
-- name    : Formalism.MainNotions.G.CountingStatementReduction.ext_poly
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:31:52.771125+00:00
-- url     : https://prove2.me/theorems/110ee09d-65a0-552c-a9fb-cc4dd369e02c
-- title:
--   Counting Statement Reduction: ext poly
-- statement:
--   The Counting Statement Reduction construction uses the ext poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2164-L2176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2164-L2176

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.ext_poly (D : Formalism.BasicNotions.D7) {K : Type} [Field K] [CharZero K] {N r n : ℕ} (Lt : Letters (Fin N))
    (S : Set (Fin N)) (φ : Fin n → Fin r) (hφ : Function.Injective φ) (la : Fin r → ℤ)
    (e' : Module.End K (MvPolynomial (Fin N × Fin r) K)) (he' : IsIsoProjSet (subOps K Lt S φ) {la ∘ φ} e') :
    ∃ P : Module.End K (MvPolynomial (Fin N × Fin r) K), P * P = P ∧
      LinearMap.range P = weightSp (glOps K r Lt S) la ⊓ hwK (subOps K Lt S φ) ∧
      LinearMap.ker P ⊓ weightSp (glOps K r Lt S) la = lowIm (subOps K Lt S φ) ⊓ weightSp (glOps K r Lt S) la ∧
      (∀ F ∈ weightSp (glOps K r Lt S) la, ∀ G ∈ weightSp (glOps K r Lt S) la, fock (P F) G = fock F (P G)) ∧
      ∀ F ∈ weightSp (glOps K r Lt S) la, P F = e' F := by sorry
