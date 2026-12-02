-- Prove2me | Theorems.hex_1a.hex_5c.Thm_Formalism_L2_G_Model_map_embS
-- name    : Formalism.L2.G.Model.map_embS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:42:41.51979+00:00
-- url     : https://prove2.me/theorems/1a5cf6b1-b490-51e7-982c-5938f5e08659
-- title:
--   Model: map emb S
-- statement:
--   The Model construction uses the map emb S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L95-L97

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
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

theorem Formalism.L2.G.Model.map_embS {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {k : ℕ} (s : S)
    (P : MvPolynomial (Fin k) R) : map f (embS R s P) = embS R' s (map f P) := by sorry
