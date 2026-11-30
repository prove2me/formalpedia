-- Prove2me | Theorems.hex_00.hex_f4.Thm_Formalism_L2_G_Model_fl_map_smul
-- name    : Formalism.L2.G.Model.fl_map_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:09:24.05708+00:00
-- url     : https://prove2.me/theorems/00f401a6-b0eb-4302-85ca-4ff142d6a187
-- title:
--   Model: fl map smul
-- statement:
--   The Model construction uses the fl map smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/MemNablaLTwLetter.lean#L99-L101

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.G.Model.fl_map_smul {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {σ : Type} (a : R) (F : MvPolynomial σ R) :
    map (algebraMap R K) (a • F) = a • map (algebraMap R K) F := by sorry
