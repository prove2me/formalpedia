-- Prove2me | Theorems.hex_07.hex_21.Thm_UpperTheory_V_AlgebraTools_SplitAlg_prod_root
-- name    : UpperTheory.V.AlgebraTools.SplitAlg.prod_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:20:58.416076+00:00
-- url     : https://prove2.me/theorems/07215ae9-a46f-444b-8013-98d59ccf0dae
-- title:
--   Split Alg: prod root
-- statement:
--   The Split Alg construction uses the prod root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TopNilDefs.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/TopNilDefs.lean#L52-L61

import Mathlib
import Definitions.hex_ae.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TopNilDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
open Polynomial
variable {R : Type} [CommRing R] (P : R[X]) (n : ℕ)

theorem UpperTheory.V.AlgebraTools.SplitAlg.prod_root :
    ∏ i : Fin n, (X - C (SplitAlg.root P n i)) = P.map (algebraMap R (SplitAlg P n)) := by sorry
