-- Prove2me | solution 1 for Formalism.L2.DIV.DivisionPackageColumns.wordFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:35:03.858389+00:00
-- url     : https://prove2.me/submissions/ca3b36c3-8ca1-4879-a284-e879c8477c76

import Mathlib
import Definitions.hex_89.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Rec
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_ca.hex_97.Def_Formalism_LocalToGlobal_HilbertRowConditions_ColumnsFunctionAtSubspaces
import Definitions.hex_d1.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeTied
import Theorems.hex_aa.hex_bd.Thm_Formalism_L2_DIV_DivisionPackageFace_wordFacts
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_DIV_DivisionPackage_wordFacts
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
variable {D : D7}
attribute [instance] DivisionRowsColumns.grp DivisionRowsColumns.fin
namespace Formalism.L2.DIV
namespace DivisionPackageColumns
theorem _root_.solution {L : SizeData₂ D} {Rt : DivisionRowsColumns L} {C Cabs : ℝ} (P : DivisionPackageColumns Rt C Cabs)
    (h2 : Formalism.MainNotions.LocalQuadraticParts.adm2 D L) (hcut : ∀ μ, Formalism.BasicNotions.DV.Used D μ → Formalism.L2.G.ServJoint.CutUp D μ)
    (hN : Formalism.BasicNotions.DV.NprimeDef D L) (u : D.what₂.Word) : WordFacts L C Cabs u :=
  DivisionPackageFace.wordFacts P.toDivisionPackageFace h2 hcut hN u
end DivisionPackageColumns
end Formalism.L2.DIV
