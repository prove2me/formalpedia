-- Prove2me | Theorems.hex_0e.hex_13.Thm_GlobalTheory_Mum_exists_pelOK_factor
-- name    : GlobalTheory.Mum.exists_pelOK_factor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:53:23.053486+00:00
-- url     : https://prove2.me/theorems/0e133a4b-adea-528f-9d0a-f905095fdcf7
-- title:
--   Mum: exists pel OK factor
-- statement:
--   The Mum construction uses the exists pel OK factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryPELTypeFactorDegData.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryPELTypeFactorDegData.lean#L20-L27

import Mathlib
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHost
import Definitions.hex_94.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodLatticeBarBar
import Definitions.hex_5f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorDegenerationDataOfUnimodularPosDefStatement
import Definitions.hex_43.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicFactorOfUnimodularTensorStatement
import Definitions.hex_1c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerRingActionOnTensorDegenerationDataAStatement
import Definitions.hex_c8.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegDataUnitaryTypeStatement
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FacAlg
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_3d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPELTypeFactorDegData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_pelOK_factor : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ D : DegData R (maximalIdeal R), Nontrivial D.toPre.X → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (H : Host E) (Dm : Datum H) (D' : DegData R (maximalIdeal R)) (_ : Module (𝓞 E) D'.toPre.X) (o : letI := H.starRing; D'.toPre.OAct (𝓞 E)), PelOK Dm D'.toPre o ∧ (∃ F : Factor D.toPre D'.toPre, F.Alg) := by sorry
