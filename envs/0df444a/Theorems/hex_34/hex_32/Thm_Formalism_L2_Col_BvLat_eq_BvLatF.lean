-- Prove2me | Theorems.hex_34.hex_32.Thm_Formalism_L2_Col_BvLat_eq_BvLatF
-- name    : Formalism.L2.Col.BvLat_eq_BvLatF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:43:17.442306+00:00
-- url     : https://prove2.me/theorems/34328189-d9e6-5307-98a1-cdec25cbc101
-- title:
--   Col: Bv Lat eq Bv Lat F
-- statement:
--   The Col construction uses the Bv Lat eq Bv Lat F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BtExistsSmulLeOfFg.lean#L244-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BtExistsSmulLeOfFg.lean#L244-L278

import Mathlib
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Theorems.hex_33.hex_f4.Thm_Formalism_L2_Col_Fields_Ok_nonempty_Tau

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)

theorem Formalism.L2.Col.BvLat_eq_BvLatF (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (j : ℕ) {w : HeightOneSpectrum (𝓞 X.K)}
    (hw : seenC Pr u w) (P : {P // P ∈ Pr.vT u}) (d : ColDeco X Pr u (R.N j)) :
    haveI := hX.nonempty_Tau
    localization₂ w.asIdeal (BvLat W u j P d) = localization₂ w.asIdeal (BvLatF W u j (tauOfC w P.1) P d) := by sorry
