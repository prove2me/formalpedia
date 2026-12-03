-- Prove2me | Theorems.hex_19.hex_fa.Thm_Formalism_FourierDecayAlt_P_PBF_pair_step
-- name    : Formalism.FourierDecayAlt.P.PBF.pair_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:09:58.604554+00:00
-- url     : https://prove2.me/theorems/19fa02d2-d1d5-40c9-9acb-c8a492d194ef
-- title:
--   PBF: pair step
-- statement:
--   The PBF construction uses the pair step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L422-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L422-L432

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

theorem Formalism.FourierDecayAlt.P.PBF.pair_step {m : ℕ} (β : V → V → ℂ) (hβ : ∀ v v', β (-v) v' = -β v v') (h : m + 1 = n + 1)
    (M : SlopeTestRemainingChoices (Fin n) (Q.Pr V)) (X : Ix (Fin (n + 1)) → V) (X' : Ix (Fin (m + 1)) → V) :
    ∑ z, β (actP (ins (0 : Fin (n + 1)) (YangianSpanCharacter.T.J (SlopeTestRemainingChoices (Fin (n + 1)) (Q.Pr V))) * liftM M) X z)
        (X' (z ∘ Fin.cast h)) =
      ∑ e, β (actP M (fun e' => X (Fin.cons 1 e')) e)
          ((fun e' => X' (Fin.cons 0 e')) (e ∘ Fin.cast (Nat.succ_injective h))) -
        ∑ e, β (actP M (fun e' => X (Fin.cons 0 e')) e)
          ((fun e' => X' (Fin.cons 1 e')) (e ∘ Fin.cast (Nat.succ_injective h))) := by sorry
