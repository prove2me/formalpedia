-- Prove2me | Theorems.hex_08.hex_9f.Thm_Formalism_MainNotions_G_CountingStatementReduction_bigcell
-- name    : Formalism.MainNotions.G.CountingStatementReduction.bigcell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:31:04.005193+00:00
-- url     : https://prove2.me/theorems/089f970c-2cdf-523a-ba37-0abeaee76a49
-- title:
--   Counting Statement Reduction: bigcell
-- statement:
--   The Counting Statement Reduction construction uses the bigcell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L446-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L446-L458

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
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O : Type} [CommRing O] {A : Type} [CommRing A] [Algebra O A]
variable {r : ℕ}
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.bigcell {n : ℕ} {c : ℤ} {ka : Fin n → ℤ} {f : GLCoord O (n + 1)} (hf : f ∈ HB O n c ka)
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (γ : Aˣ) (hγ : g 0 0 = γ)
    (hg : IsUnit (aeval (fun x : Fin (n + 1) × Fin (n + 1) => g x.1 x.2) (genMat O (n + 1)).det))
    (h2 : IsUnit (aeval (fun x : Fin (n + 1) × Fin (n + 1) => blk (cellW g γ) (cellD g γ) x.1 x.2)
      (genMat O (n + 1)).det)) :
    evalG (R := O) g hg f = ((γ ^ c : Aˣ) : A) * evalG (R := O) (blk (cellW g γ) (cellD g γ)) h2 f := by sorry
