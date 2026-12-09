-- Prove2me | Theorems.hex_30.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FinAll_iotaMulti_coe_eq_det_smul
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FinAll.iotaMulti_coe_eq_det_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:03:38.065666+00:00
-- url     : https://prove2.me/theorems/305a9868-112e-5a07-be19-0fbc27249810
-- title:
--   Fin All: iota Multi coe eq det smul
-- statement:
--   The Fin All construction uses the iota Multi coe eq det smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteConstantAllHolds.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteConstantAllHolds.lean#L16-L28

import Mathlib
import Definitions.hex_c1.hex_77.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FinConstFor
import Definitions.hex_17.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperNormalCompactificationStatement
import Definitions.hex_ff.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureBasisStatement
import Definitions.hex_f6.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLinePAdicBoundStatement
import Definitions.hex_13.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeValuationAgreeStatement
import Definitions.hex_b1.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLinePAdicFrameStatement
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteConstantAllHolds
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FinAll
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.FinAll.iotaMulti_coe_eq_det_smul {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {r : ℕ}
    {S : Submodule R M} (c : Module.Basis (Fin r) R S) (v : Fin r → S) :
    exteriorPower.ιMulti R r (fun i => (v i : M)) =
      c.det v • exteriorPower.ιMulti R r (fun i => (c i : M)) := by sorry
