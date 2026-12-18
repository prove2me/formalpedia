-- Prove2me | Theorems.hex_10.hex_2b.Thm_GlobalTheory_FracDescend_bcTate_bijective
-- name    : GlobalTheory.FracDescend.bcTate_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:15.13398+00:00
-- url     : https://prove2.me/theorems/102b2fa7-aa15-5691-bb84-4c7206c72bd6
-- title:
--   Frac Descend: bc Tate bijective
-- statement:
--   The Frac Descend construction uses the bc Tate bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleExtensionOfGeneric.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleExtensionOfGeneric.lean#L30-L47

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_91.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleExtensionOfGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FracDescend
variable {p : ℕ} [Fact p.Prime] {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K]

theorem GlobalTheory.FracDescend.bcTate_bijective (G : PDivGroup p R) : Function.Bijective (bcTate (G := G) K) := by sorry
