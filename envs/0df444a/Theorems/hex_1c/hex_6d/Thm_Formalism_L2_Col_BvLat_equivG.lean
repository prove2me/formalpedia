-- Prove2me | Theorems.hex_1c.hex_6d.Thm_Formalism_L2_Col_BvLat_equivG
-- name    : Formalism.L2.Col.BvLat_equivG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:42:51.636155+00:00
-- url     : https://prove2.me/theorems/1c6d9059-8ff8-56da-8d4f-89c440f1d2ba
-- title:
--   Col: Bv Lat equiv G
-- statement:
--   The Col construction uses the Bv Lat equiv G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BtExistsSmulLeOfFg.lean#L195-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BtExistsSmulLeOfFg.lean#L195-L200

import Mathlib
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.BvLat_equivG (u : Pr.Word) (j : ℕ) (Λ : LevFam X.E X.K (R.N j) Pr.vGs) (P : {P // P ∈ Pr.vT u})
    (g : (formGSD (colVal W u j (Pr.vT u) Pr.vGs) Λ).G) (d : (formGSD (colVal W u j (Pr.vT u) Pr.vGs) Λ).D) :
    BvLat W u j P (g • d) =
      (BvLat W u j P d).map (((formGSD (colVal W u j (Pr.vT u) Pr.vGs) Λ).ρ g).restrictScalars (𝓞 X.K)) := by sorry
