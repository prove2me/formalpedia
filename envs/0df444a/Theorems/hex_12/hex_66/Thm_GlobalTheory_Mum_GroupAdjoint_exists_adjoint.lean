-- Prove2me | Theorems.hex_12.hex_66.Thm_GlobalTheory_Mum_GroupAdjoint_exists_adjoint
-- name    : GlobalTheory.Mum.GroupAdjoint.exists_adjoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:50:35.70161+00:00
-- url     : https://prove2.me/theorems/1266f345-e89a-5d4a-b915-e0edd2d6c3b9
-- title:
--   Group Adjoint: exists adjoint
-- statement:
--   The Group Adjoint construction uses the exists adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdjointEndomorphismUniformisedGroup.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdjointEndomorphismUniformisedGroup.lean#L23-L47

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_21.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfGenericNormalLocalBaseStatement
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianExtensionOverNormalBase
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdjointEndomorphismsCubeLBOfDenseFibres
import Definitions.hex_61.hex_ab.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_DualAbelianSchemes_TrivLocusFlat
import Definitions.hex_02.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointEndomorphismUniformisedGroup
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d7.hex_cf.Thm_GlobalTheory_HalfPairing_exists_adjoint
import Theorems.hex_31.hex_58.Thm_GlobalTheory_HeckeTate_exists_adjoint
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.GroupAdjoint
open GlobalTheory.CechPic GlobalTheory.AbDual

theorem GlobalTheory.Mum.GroupAdjoint.exists_adjoint {K : Type} [CommRing K] (Q : PolAV (Sp K)) (f : Q.A ⟶ Q.A) [IsMonHom f] :
    ∃ x : Q.A ⟶ Q.A, IsMonHom x ∧ ∀ (Y : Over (Sp K)) (a b : Y ⟶ Q.A),
      lam (cls Q.L Q.isLB) (a ≫ f) b = lam (cls Q.L Q.isLB) a (b ≫ x) := by sorry
