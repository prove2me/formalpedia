-- Prove2me | Theorems.hex_08.hex_1a.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_blocks_eq
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.blocks_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:59:18.45326+00:00
-- url     : https://prove2.me/theorems/081ae17e-74ba-580e-af35-3a57590609a9
-- title:
--   Br: blocks eq
-- statement:
--   The Br construction uses the blocks eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L267-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L267-L300

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.LargeLevelLemmas
open Formalism.MainNotions.LargeLevelLemmas.Br
open Formalism.NG Matrix Module Kronecker
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {X' : Type} {n : Type} [Fintype n] [DecidableEq n] {r t : ℕ}
  (A : Subalgebra O (X' → Matrix n n O)) (π' : X')
variable (e : (n → FractionRing O) ≃ₗ[FractionRing O]
    ((Fin r → FractionRing O) × (Fin t → FractionRing O)))
  (ψρ : A → Matrix (Fin r) (Fin r) O) (ψχ : Fin t → A → O)
  (hint : ∀ (a : A) u, e (((a : X' → Matrix n n O) π').map (algebraMap O (FractionRing O)) *ᵥ u) =
    ((ψρ a).map (algebraMap O (FractionRing O)) *ᵥ (e u).1,
      fun c => algebraMap O (FractionRing O) (ψχ c a) * (e u).2 c))
include hint

theorem Formalism.MainNotions.LargeLevelLemmas.Br.blocks_eq (a : A) :
    (fromBlocks (ψρ a) 0 0 (diagonal fun c => ψχ c a)).map (algebraMap O (FractionRing O)) =
      LinearMap.toMatrix' ((e.trans (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin t)
          (FractionRing O) (FractionRing O)).symm).toLinearMap) * evK A π' a *
        LinearMap.toMatrix' ((e.trans (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin t)
          (FractionRing O) (FractionRing O)).symm).symm.toLinearMap) := by sorry
