-- Prove2me | Theorems.hex_0c.hex_c3.Thm_Formalism_MainNotions_LargeLevelLemmas_Br_det_at
-- name    : Formalism.MainNotions.LargeLevelLemmas.Br.det_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:01:43.194012+00:00
-- url     : https://prove2.me/theorems/0cc34d4d-dc9b-5b22-9b79-3e297fadd2c6
-- title:
--   Br: det at
-- statement:
--   The Br construction uses the det at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L302-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L302-L320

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

theorem Formalism.MainNotions.LargeLevelLemmas.Br.det_at (g : ℕ) (Θ : Matrix (Fin g) (Fin g) A) :
    (bigMat (fun a : A => (a : X' → Matrix n n O) π') Θ).det =
      (bigMat ψρ Θ).det * ∏ c, (bigMat (fun a => (Matrix.of fun _ _ : Unit => ψχ c a)) Θ).det := by sorry
