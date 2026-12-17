-- Prove2me | Theorems.hex_03.hex_0e.Thm_P2M_GlobalTheory_FlagSmooth_smooth___96d1c2d1680a
-- name    : P2M_GlobalTheory_FlagSmooth_smooth___96d1c2d1680a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:35:31.635278+00:00
-- url     : https://prove2.me/theorems/030eb73f-40b5-5202-ab88-451986adfcc6
-- title:
--   P2 M Global Theory Flag Smooth smooth   96d1c2d1680a: P2 M Global Theory Flag Smooth smooth   96d1c2d1680a
-- statement:
--   The P2 M Global Theory Flag Smooth smooth   96d1c2d1680a construction uses the P2 M Global Theory Flag Smooth smooth   96d1c2d1680a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagComponentProjectionSmooth.lean#L38-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagComponentProjectionSmooth.lean#L38-L59

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_8b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyQuasiFiniteOfUniqueGeomPointsStatement
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeomStatement
import Definitions.hex_eb.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalSmoothLocalModelStatement
import Definitions.hex_d0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmooth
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.FlagSmooth

theorem P2M_GlobalTheory_FlagSmooth_smooth___96d1c2d1680a : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp), Smooth (Φ.C k).π := by sorry

alias «GlobalTheory».«FlagSmooth».«smooth_π» := P2M_GlobalTheory_FlagSmooth_smooth___96d1c2d1680a
