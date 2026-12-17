-- Prove2me | Theorems.hex_02.hex_2f.Thm_UpperTheory_generic_fibre_open_projective
-- name    : UpperTheory.generic_fibre_open_projective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:54:13.497484+00:00
-- url     : https://prove2.me/theorems/022f1b5e-516a-57bc-a873-ea2cf0f0e615
-- title:
--   Upper Theory: generic fibre open projective
-- statement:
--   The Upper Theory construction uses the generic fibre open projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/GenericFibreOpenProjective.lean#L45-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/GenericFibreOpenProjective.lean#L45-L74

import Mathlib
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToIThCapDegOfAddNsmulDivP
import Definitions.hex_3d.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChiLenPicPushforwardOfIsClosedImmersion
import Definitions.hex_8d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimGen
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericFibreOpenProjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_79.hex_1f.Thm_Formalism_L2_Pj_genFibre
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ConsGeo
set_option backward.isDefEq.respectTransparency false

theorem UpperTheory.generic_fibre_open_projective :
    ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] (B : GlobalTheory.Vert.Model O), IsIntegral B.toBase.genFibre ∧ IsOpenImmersion B.toBase.genFibreι ∧ Set.range B.toBase.genFibreι = B.gen ∧ IsProjOver B.toBase.genFibreStr ∧ topologicalKrullDim B.toBase.genFibre = B.relDim ∧ ∃ ε : K ≃+* B.toBase.fnField, B.toBase.genFibreStr ≫ spMap ε.toRingHom ≫ spMap (algebraMap O K) = B.toBase.genFibreι ≫ B.str := by sorry
