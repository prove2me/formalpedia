-- Prove2me | Theorems.hex_02.hex_03.Thm_GlobalTheory_ProjModel_exists_model
-- name    : GlobalTheory.ProjModel.exists_model
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:41:52.559537+00:00
-- url     : https://prove2.me/theorems/0203724f-06dd-53f1-ae8f-b15fce155cf1
-- title:
--   Proj Model: exists model
-- statement:
--   The Proj Model construction uses the exists model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingKrullDimRingOfIntegers.lean#L85-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RingKrullDimRingOfIntegers.lean#L85-L99

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts
open GlobalTheory GlobalTheory.ProjModel
variable (F : Type) [Field F] [NumberField F] (n : ℕ)

theorem GlobalTheory.ProjModel.exists_model : ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), ∃ (M : TrueGeo.Model (proj F n)) (L : HermLB M.p) (Δ : (proj F n).Dv) (r : (L.B.pull M.j).ι → (proj F n).Fnˣ), Presents Δ (L.B.pull M.j) r ∧ (proj F n).inter (fun _ => Δ) = 1 ∧ ArInt.NefFib L ∧ ∀ x : M.X, ∃ s ∈ L.smallSec, x ∈ ReciprocityTheory.ChartRestriction.G.Out.nonzeroLocus s := by sorry
