-- Prove2me | Theorems.hex_3d.hex_eb.Thm_GlobalTheory_MixedGlobalChern_mean_one
-- name    : GlobalTheory.MixedGlobalChern.mean_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:10:28.733022+00:00
-- url     : https://prove2.me/theorems/3deb4192-65c3-51ca-9cba-71bbf2b6c273
-- title:
--   Mixed Global Chern: mean one
-- statement:
--   The Mixed Global Chern construction uses the mean one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalAtOfLocalRoots.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlobalAtOfLocalRoots.lean#L48-L51

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
import Definitions.hex_e2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalAtOfLocalRoots
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open Finset GlobalTheory.HodgeTateGlobal
open GlobalTheory GlobalTheory.MixedGlobalChern

theorem GlobalTheory.MixedGlobalChern.mean_one {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∑ la, w la = 1) (F f : ι → ℝ) (c : ℝ)
    (hF : ∀ la, F la = w la * f la) (h : ∀ la, f la = c) : ∑ la, F la = c := by sorry
