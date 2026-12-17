-- Prove2me | Theorems.hex_19.hex_ec.Thm_GlobalTheory_Mean4O_RootLine_isPreimmersion_j
-- name    : GlobalTheory.Mean4O.RootLine.isPreimmersion_j
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:45:20.512549+00:00
-- url     : https://prove2.me/theorems/19ec7823-94fe-53e9-8cdb-b3510f264fdb
-- title:
--   Root Line: is Preimmersion j
-- statement:
--   The Root Line construction uses the is Preimmersion j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleFiniteIndex.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleFiniteIndex.lean#L86-L88

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_a1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEq
import Definitions.hex_e6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalCoordinatesExtendProjectiveSpace
import Definitions.hex_be.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndex
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TrueGeo_SmallSec_isPreimmersion_j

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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory.TrueGeo.SmallSec
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.RootLine
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.Mean4O.RootLine.isPreimmersion_j (V : Cover Y) : IsPreimmersion V.j := by sorry
