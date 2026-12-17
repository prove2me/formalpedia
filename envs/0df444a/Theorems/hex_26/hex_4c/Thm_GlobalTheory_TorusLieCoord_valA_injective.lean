-- Prove2me | Theorems.hex_26.hex_4c.Thm_GlobalTheory_TorusLieCoord_valA_injective
-- name    : GlobalTheory.TorusLieCoord.valA_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:22:17.871909+00:00
-- url     : https://prove2.me/theorems/264cd6d9-e9c9-532c-ac53-0d904d18a393
-- title:
--   Torus Lie Coord: val A injective
-- statement:
--   The Torus Lie Coord construction uses the val A injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusLieAlgebraCoordinateLinearEquiv.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusLieAlgebraCoordinateLinearEquiv.lean#L54-L60

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_f4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLieAlgebraCoordinateLinearEquiv
import Theorems.hex_75.hex_48.Thm_GlobalTheory_ArcTransport_GtRel_torus
import Theorems.hex_d4.hex_5a.Thm_GlobalTheory_ArcTransport_IsTransport_torus
import Theorems.hex_48.hex_c7.Thm_GlobalTheory_MatchRigid_IsTransport_torus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraMaps (torus lieMap lieAdd LieCongr IsLieLinear lieCoord)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusLieCoord
variable {R : Type} [CommRing R] {r : ℕ}

theorem GlobalTheory.TorusLieCoord.valA_injective {A : Type} [CommRing A] [Algebra R A] {s t : specO R A ⟶ torus R r}
    (h : ∀ χ, valA s χ = valA t χ) : s = t := by sorry
