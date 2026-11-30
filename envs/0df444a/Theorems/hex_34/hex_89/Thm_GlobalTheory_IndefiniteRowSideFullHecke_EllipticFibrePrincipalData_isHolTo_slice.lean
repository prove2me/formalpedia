-- Prove2me | Theorems.hex_34.hex_89.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EllipticFibrePrincipalData_isHolTo_slice
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isHolTo_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:06:32.549128+00:00
-- url     : https://prove2.me/theorems/34899cc8-fcc6-5908-953e-afb4519a38f5
-- title:
--   Elliptic Fibre Principal Data: is Hol To slice
-- statement:
--   The Elliptic Fibre Principal Data construction uses the is Hol To slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/EllipticFibrePrincipalData.lean#L107-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/EllipticFibrePrincipalData.lean#L107-L121

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isHolTo_slice {g : ℕ} {X : Scheme.{0}} {e : (Fin g → ℂ) → (Sp ℂ ⟶ X)}
    (h : IsHolTo ((Set.univ : Set (Fin 0 → ℂ)) ×ˢ (Set.univ : Set (Fin g → ℂ))) fun bz => e bz.2) :
    IsHolTo Set.univ e := by sorry
