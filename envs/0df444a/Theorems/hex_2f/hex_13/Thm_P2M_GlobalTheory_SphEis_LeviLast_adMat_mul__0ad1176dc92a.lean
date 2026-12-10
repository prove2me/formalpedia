-- Prove2me | Theorems.hex_2f.hex_13.Thm_P2M_GlobalTheory_SphEis_LeviLast_adMat_mul__0ad1176dc92a
-- name    : P2M_GlobalTheory_SphEis_LeviLast_adMat_mul__0ad1176dc92a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:10:47.973489+00:00
-- url     : https://prove2.me/theorems/2f13876f-ff5d-5f09-a4d3-916f66872808
-- title:
--   P2 M Global Theory Sph Eis Levi Last ad Mat mul  0ad1176dc92a: P2 M Global Theory Sph Eis Levi Last ad Mat mul  0ad1176dc92a
-- statement:
--   The P2 M Global Theory Sph Eis Levi Last ad Mat mul  0ad1176dc92a construction uses the P2 M Global Theory Sph Eis Levi Last ad Mat mul  0ad1176dc92a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicLeviNormOneLastColumnProdEquiv.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicLeviNormOneLastColumnProdEquiv.lean#L37-L38

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNeTopOfContinuousMulEquivSubgroup
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsLv
import Definitions.hex_af.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionCommuteOfFixesIsotropicColumns
import Definitions.hex_41.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfFrameCols
import Definitions.hex_d4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneModularCharacter
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicLeviNormOneLastColumnProdEquiv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_27.hex_b1.Thm_P2M_GlobalTheory_SphEis_ColImg_adMat_mul__14ab0ed1fa87

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.LeviLast
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}

theorem P2M_GlobalTheory_SphEis_LeviLast_adMat_mul__0ad1176dc92a {a b c : ℕ} (A : Matrix (Fin a) (Fin b) E) (B : Matrix (Fin b) (Fin c) E) :
    adMat F (A * B) = adMat F A * adMat F B := by sorry

alias «GlobalTheory».«SphEis».«LeviLast».«adMat_mul'» := P2M_GlobalTheory_SphEis_LeviLast_adMat_mul__0ad1176dc92a
