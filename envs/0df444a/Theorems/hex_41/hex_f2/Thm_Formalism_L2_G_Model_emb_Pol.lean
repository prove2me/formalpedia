-- Prove2me | Theorems.hex_41.hex_f2.Thm_Formalism_L2_G_Model_emb_Pol
-- name    : Formalism.L2.G.Model.emb_Pol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:29:33.261152+00:00
-- url     : https://prove2.me/theorems/41f252cf-3f63-5dee-b2bb-fb939c6c9dcc
-- title:
--   Model: emb Pol
-- statement:
--   The Model construction uses the emb Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L197-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/PolynomialThetaProduct.lean#L197-L215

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

theorem Formalism.L2.G.Model.emb_Pol {R : Type} [CommRing R] {k a : ℕ} (s : S) (P : MvPolynomial (Fin k) R) (hP : P ∈ Hd R k a) :
    embS R s P ∈ Pol R k (Pi.single s a : S → ℕ) := by sorry
