-- Prove2me | Theorems.hex_03.hex_54.Thm_GlobalTheory_LocM_PolData_jIdl_ofNoBoundary
-- name    : GlobalTheory.LocM.PolData.jIdl_ofNoBoundary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T05:10:17.414048+00:00
-- url     : https://prove2.me/theorems/0354367f-da09-58a8-8db1-a01855adabaa
-- title:
--   Pol Data: j Idl of No Boundary
-- statement:
--   The Pol Data construction uses the j Idl of No Boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIvDOfDefinite.lean#L354-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIvDOfDefinite.lean#L354-L358

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.LocM.PolData.jIdl_ofNoBoundary (Z : Mdl Y i₀) [IsIso Z.π] (h : ∀ σ, Z.ty σ = ∅) (hb : ∀ x ∈ Z.genO, x ∈ Z.opn)
    (φ : InvFun (𝓞 E)) : (PolData.ofNoBoundary Z h hb φ).jIdl.1 = ⊤ := by sorry
