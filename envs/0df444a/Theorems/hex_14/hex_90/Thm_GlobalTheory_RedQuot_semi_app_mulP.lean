-- Prove2me | Theorems.hex_14.hex_90.Thm_GlobalTheory_RedQuot_semi_app_mulP
-- name    : GlobalTheory.RedQuot.semi_app_mulP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T03:18:12.899409+00:00
-- url     : https://prove2.me/theorems/1490ca1c-98bd-5755-bb3b-e84243f65976
-- title:
--   Red Quot: semi app mul P
-- statement:
--   The Red Quot construction uses the semi app mul P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusQuasiInverseScaling.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusQuasiInverseScaling.lean#L16-L20

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
import Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulPowApp
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_5f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusQuasiInverseScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB mulN)
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.SerreTate
open GlobalTheory.DeRham (spOver)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RedQuot
open Coalgebra Bialgebra

theorem GlobalTheory.RedQuot.semi_app_mulP {p : ℕ} {R R₀ : Type} [CommRing R] [CommRing R₀] {σ : R →+* R₀}
    {G : PDivGroup p R} {G₀ : PDivGroup p R₀} (s : SemiHom σ G₀ G) (n : ℕ) (a : G.A n) :
    s.app (n + 1) (G.mulP n a) = G₀.mulP n (s.app n a) := by sorry
