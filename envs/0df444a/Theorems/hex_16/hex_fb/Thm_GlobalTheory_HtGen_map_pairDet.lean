-- Prove2me | Theorems.hex_16.hex_fb.Thm_GlobalTheory_HtGen_map_pairDet
-- name    : GlobalTheory.HtGen.map_pairDet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:16:05.227687+00:00
-- url     : https://prove2.me/theorems/16fb6384-2dce-5666-806f-827c17a97630
-- title:
--   Ht Gen: map pair Det
-- statement:
--   The Ht Gen construction uses the map pair Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitKOfIsAlgClosed.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitKOfIsAlgClosed.lean#L41-L47

import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_e5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitTorsAlgClosedFractionField
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open GlobalTheory GlobalTheory.HtGen
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.HtGen.map_pairDet {R S J : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g m k : ℕ} (h : J → Fin g → R)
    (a : Fin m → Fin g → R) (hk : k ≤ m) (σ : Fin k → J) :
    φ (pairDet h a hk σ) = pairDet (fun j i => φ (h j i)) (fun l i => φ (a l i)) hk σ := by sorry
