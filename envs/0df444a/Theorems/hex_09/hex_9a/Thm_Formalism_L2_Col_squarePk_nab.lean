-- Prove2me | Theorems.hex_09.hex_9a.Thm_Formalism_L2_Col_squarePk_nab
-- name    : Formalism.L2.Col.squarePk_nab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:53:50.074165+00:00
-- url     : https://prove2.me/theorems/099a5485-8861-51d0-be63-63429f4592c5
-- title:
--   Col: square Pk nab
-- statement:
--   The Col construction uses the square Pk nab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L209-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefColLemmas.lean#L209-L213

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable (X : Fields) {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))

theorem Formalism.L2.Col.squarePk_nab {ga : UF X.E n} {d d' : D} (h : L d' = gmap ga.1 (L d)) :
    (squarePk X lam L).Nab d' = ((squarePk X lam L).Nab d).map (((squarePk X lam L).rho ga).restrictScalars (𝓞 X.K)) := by sorry
