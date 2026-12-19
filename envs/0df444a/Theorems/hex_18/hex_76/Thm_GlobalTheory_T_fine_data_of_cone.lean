-- Prove2me | Theorems.hex_18.hex_76.Thm_GlobalTheory_T_fine_data_of_cone
-- name    : GlobalTheory.T.fine_data_of_cone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:47:16.348484+00:00
-- url     : https://prove2.me/theorems/1876843c-d0ab-5658-b864-898b6b41fda1
-- title:
--   T: fine data of cone
-- statement:
--   The T construction uses the fine data of cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FineDataOfConeStatement.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FineDataOfConeStatement.lean#L9-L13

import Mathlib
import Definitions.hex_43.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FineDataOfCone
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_f6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FineDataOfConeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fine_data_of_cone : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R]
    [IsLocalRing R] (t : SAB H (Sp R)) (P : PELUnif (maximalIdeal R) t) (m N : ℕ)
    (γ : Fin m → LinearMap.BilinForm ℤ P.D.toPre.X), IsCN R → P.TorsionIso → InCone P.D.toPre γ → IsFine N γ →
    FineData P.D.toPre N := by sorry
