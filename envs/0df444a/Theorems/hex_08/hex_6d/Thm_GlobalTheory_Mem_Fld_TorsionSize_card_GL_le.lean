-- Prove2me | Theorems.hex_08.hex_6d.Thm_GlobalTheory_Mem_Fld_TorsionSize_card_GL_le
-- name    : GlobalTheory.Mem.Fld.TorsionSize.card_GL_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:18:40.477433+00:00
-- url     : https://prove2.me/theorems/086de51b-a905-59fe-9ae1-094833a10c0f
-- title:
--   Torsion Size: card GL le
-- statement:
--   The Torsion Size construction uses the card GL le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FieldDatumSizeLogDiscriminant.lean#L169-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FieldDatumSizeLogDiscriminant.lean#L169-L174

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_ab.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTorsionParamLattice
import Definitions.hex_95.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscFieldEqTorsionField
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramInIffDifferentIdealEqTop
import Definitions.hex_c9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AbelianUnramIn
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsRayIntermediateField
import Definitions.hex_b7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsImagQuadraticHost
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LogRootDiscrLeOfNatCastMemDifferentIdeal
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_74.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeDvdNatCastMem
import Definitions.hex_93.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FieldDatumSizeLogDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.Fld.TorsionSize

theorem GlobalTheory.Mem.Fld.TorsionSize.card_GL_le : Nat.card (GL (Fin 2) (ZMod 12)) ≤ 20736 := by sorry
