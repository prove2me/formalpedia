-- Prove2me | Theorems.hex_16.hex_2f.Thm_GlobalTheory_ProjVar_Var_bpf_iff
-- name    : GlobalTheory.ProjVar.Var.bpf_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:37:51.267093+00:00
-- url     : https://prove2.me/theorems/162faf36-9570-5af5-872a-ad368da4366f
-- title:
--   Var: bpf iff
-- statement:
--   The Var construction uses the bpf iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L307-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRiemannRochSpaceIffRegularAtEverywhere.lean#L307-L308

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
variable {Δ : Y.Dv} {n : ℕ} (b : Fin n → Y.H0 Δ)

theorem GlobalTheory.ProjVar.Var.bpf_iff : Y.bpf Δ (Set.range fun j => (b j : Y.Fn)) ↔ (Y.linSys b).BasePointFree := by sorry
