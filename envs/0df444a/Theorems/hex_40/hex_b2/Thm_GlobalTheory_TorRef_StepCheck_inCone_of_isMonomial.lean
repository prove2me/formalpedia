-- Prove2me | Theorems.hex_40.hex_b2.Thm_GlobalTheory_TorRef_StepCheck_inCone_of_isMonomial
-- name    : GlobalTheory.TorRef.StepCheck.inCone_of_isMonomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:31:32.805576+00:00
-- url     : https://prove2.me/theorems/40b270e9-5b5d-5eeb-a3a1-449317bae56c
-- title:
--   Step Check: in Cone of is Monomial
-- statement:
--   The Step Check construction uses the in Cone of is Monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L174-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L174-L213

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormAtIdOfIsMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.StepCheck
variable {R : Type} [CommRing R] [IsDomain R] {Dg : DegPre R}

theorem GlobalTheory.TorRef.StepCheck.inCone_of_isMonomial {m : ℕ} {t : Fin m → R} {γ : Fin m → LinearMap.BilinForm ℤ Dg.X}
    (hs : ∀ i y z, γ i y z = γ i z y) (h : IsMonomial Dg t γ) : InCone Dg γ := by sorry
