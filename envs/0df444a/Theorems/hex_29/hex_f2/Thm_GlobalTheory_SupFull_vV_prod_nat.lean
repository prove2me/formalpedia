-- Prove2me | Theorems.hex_29.hex_f2.Thm_GlobalTheory_SupFull_vV_prod_nat
-- name    : GlobalTheory.SupFull.vV_prod_nat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:29:19.099256+00:00
-- url     : https://prove2.me/theorems/29f2cf19-e573-52d0-9a1e-9a3bf85d9a25
-- title:
--   Sup Full: v V prod nat
-- statement:
--   The Sup Full construction uses the v V prod nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulShortNonneg.lean#L256-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulShortNonneg.lean#L256-L266

import Mathlib
import Definitions.hex_4d.hex_2d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_VdHLeNatAbs
import Definitions.hex_af.hex_56.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortGeneratorPlaceValuationBoundProof
import Definitions.hex_2d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulShortNonneg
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.SupFull
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShortBound

theorem GlobalTheory.SupFull.vV_prod_nat (T : CDVR) (s : Finset ℕ) (hs : ∀ p ∈ s, p ≠ 0) :
    vV T.V ((∏ p ∈ s, p : ℕ) : T.Fr) = ∑ p ∈ s, vV T.V (p : T.Fr) := by sorry
