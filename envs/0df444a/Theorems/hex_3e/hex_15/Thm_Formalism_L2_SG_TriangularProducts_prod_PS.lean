-- Prove2me | Theorems.hex_3e.hex_15.Thm_Formalism_L2_SG_TriangularProducts_prod_PS
-- name    : Formalism.L2.SG.TriangularProducts.prod_PS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:42:34.969527+00:00
-- url     : https://prove2.me/theorems/3e1545d6-872b-5e0a-bfb8-12d536b3cc04
-- title:
--   Triangular Products: prod PS
-- statement:
--   The Triangular Products construction uses the prod PS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TriangularProducts.lean#L63-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TriangularProducts.lean#L63-L100

import Mathlib
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_79.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TriangularProducts
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TriangularProducts

theorem Formalism.L2.SG.TriangularProducts.prod_PS {M : Type*} [CommMonoid M] (F : ℕ → M) :
    ∀ S : List ℕ, ∏ q ∈ PS S, F (q.2 - q.1) = (S.map fun s => ∏ m ∈ Ico 1 s, F m ^ (s - m)).prod
  := by sorry
