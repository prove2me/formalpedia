-- Prove2me | Theorems.hex_47.hex_c8.Thm_GlobalTheory_GenFan_inCone_empty
-- name    : GlobalTheory.GenFan.inCone_empty
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:53:33.052732+00:00
-- url     : https://prove2.me/theorems/47c8004c-6c30-5ab8-bd50-98caf3c7e6ad
-- title:
--   Gen Fan: in Cone empty
-- statement:
--   The Gen Fan construction uses the in Cone empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeAtInteriorPoint.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeAtInteriorPoint.lean#L32-L38

import Mathlib
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_0e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompleteLocalEtaleNeighbourhoodStatement
import Definitions.hex_4e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiAbelianPolarizedStatement
import Definitions.hex_59.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformizationAbelianStatement
import Definitions.hex_ed.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtInteriorPoint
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.GenFan
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.GenFan.inCone_empty {R : Type} [CommRing R] [IsDomain R] (Dg : DegPre R) [Subsingleton Dg.X] :
    InCone Dg (m := 0) Fin.elim0 := by sorry
