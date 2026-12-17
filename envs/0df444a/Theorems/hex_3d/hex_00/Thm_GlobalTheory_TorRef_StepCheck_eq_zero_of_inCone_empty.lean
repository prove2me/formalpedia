-- Prove2me | Theorems.hex_3d.hex_00.Thm_GlobalTheory_TorRef_StepCheck_eq_zero_of_inCone_empty
-- name    : GlobalTheory.TorRef.StepCheck.eq_zero_of_inCone_empty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:22.204478+00:00
-- url     : https://prove2.me/theorems/3d00f184-6678-5c84-9e6e-8b86d191eabd
-- title:
--   Step Check: eq zero of in Cone empty
-- statement:
--   The Step Check construction uses the eq zero of in Cone empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L215-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L215-L221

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

theorem GlobalTheory.TorRef.StepCheck.eq_zero_of_inCone_empty [IsLocalRing R] (hR : CDvr R) {ϖ : R} (hϖ : Irreducible ϖ)
    {be : LinearMap.BilinForm ℤ Dg.X} (hs : ∀ y z, be y z = be z y) (h : IsMonomial Dg ![ϖ] ![be])
    (hc : InCone Dg (![] : Fin 0 → _)) : be = 0 := by sorry
