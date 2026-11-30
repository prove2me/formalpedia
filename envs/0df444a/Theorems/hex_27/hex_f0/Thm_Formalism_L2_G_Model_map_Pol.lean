-- Prove2me | Theorems.hex_27.hex_f0.Thm_Formalism_L2_G_Model_map_Pol
-- name    : Formalism.L2.G.Model.map_Pol
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:00:50.091673+00:00
-- url     : https://prove2.me/theorems/27f0c0df-d063-5561-afd5-8f780d12dd2b
-- title:
--   Model: map Pol
-- statement:
--   The Model construction uses the map Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L186-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L186-L190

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

theorem Formalism.L2.G.Model.map_Pol {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {k : ℕ} {d : S → ℕ}
    (P : MvPolynomial (S × Fin k) R) (hP : P ∈ Pol R k d) : map f P ∈ Pol R' k d := by sorry
