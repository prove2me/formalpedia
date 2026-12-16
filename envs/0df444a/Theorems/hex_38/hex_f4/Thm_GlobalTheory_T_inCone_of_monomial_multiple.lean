-- Prove2me | Theorems.hex_38.hex_f4.Thm_GlobalTheory_T_inCone_of_monomial_multiple
-- name    : GlobalTheory.T.inCone_of_monomial_multiple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:12:50.049487+00:00
-- url     : https://prove2.me/theorems/38f48e5a-3db3-5408-a99d-5d7a2bd78f3b
-- title:
--   T: in Cone of monomial multiple
-- statement:
--   The T construction uses the in Cone of monomial multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InConeOfMonomialMultipleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InConeOfMonomialMultipleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_16.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfMonomialMultiple
import Mathlib
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_b1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfMonomialMultipleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inCone_of_monomial_multiple : ∀ {R : Type} [CommRing R] [IsDomain R] (Dg : DegPre R) {m : ℕ} (t : Fin m → R) (γ δ : Fin m → LinearMap.BilinForm ℤ Dg.X) (N : ℕ), 0 < N → (∀ i, γ i = (N : ℤ) • δ i) → (∀ i y z, δ i y z = δ i z y) → (∀ i, δ i ≠ 0) → IsMonomial Dg t γ → InCone Dg δ := by sorry
