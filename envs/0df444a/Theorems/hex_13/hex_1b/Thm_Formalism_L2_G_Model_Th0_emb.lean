-- Prove2me | Theorems.hex_13.hex_1b.Thm_Formalism_L2_G_Model_Th0_emb
-- name    : Formalism.L2.G.Model.Th0_emb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:47:15.657436+00:00
-- url     : https://prove2.me/theorems/131b00ac-6473-5ce0-8fbc-8672fb371dee
-- title:
--   Model: Th0 emb
-- statement:
--   The Model construction uses the Th0 emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L125-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L125-L129

import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.L2.G.Model.Th0_emb (R : Type) [CommRing R] (m : ℕ) (vec : S → Bool) (s : S) (P : MvPolynomial (Fin (m + 1)) R) :
    Th0 R m vec (embS R s P) = blockEmb R s (theta R m (vec s) P) := by sorry
