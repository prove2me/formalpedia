-- Prove2me | Theorems.hex_2c.hex_68.Thm_GlobalTheory_T_exists_boundary_potential_snc
-- name    : GlobalTheory.T.exists_boundary_potential_snc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:57:56.253608+00:00
-- url     : https://prove2.me/theorems/2c684e42-5c50-5bb9-94df-83e618628288
-- title:
--   T: exists boundary potential snc
-- statement:
--   The T construction uses the exists boundary potential snc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundaryPotentialSncStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundaryPotentialSncStatement.lean#L10-L11

import Mathlib
import Definitions.hex_62.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundaryPotentialSnc
import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_be.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundaryPotentialSncStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_boundary_potential_snc : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (a : Fin (M.n + 1)) (m : ℕ) (C : Fin m → Closeds Y.X) (n : Fin m → Pts Y (I.ε a) → ℝ), Y.dim = e → (∀ y : Y.X, LSncAt Y.X C y) → (∀ i, IsDivNorm (Y.an (I.ε a)) (C i) (n i)) → (∀ z, z ∈ M.Z a ↔ ∃ i, under (I.pt a z) ∈ C i) → (∀ z, z ∉ M.Z a → M.r a z = Real.exp 1 - Real.log ((∏ i, n i (I.pt a z)) ^ 2)) → ∃ (L : LocPot (M.X a)) (t : M.X a → M.X a → ℂ), IsBdSec (M.A a) (M.Z a) (M.r a) L t ∧ IsSNC (M.A a) L t (fun _ : Fin m => 1) fun i => {z | under (I.pt a z) ∈ C i} := by sorry
