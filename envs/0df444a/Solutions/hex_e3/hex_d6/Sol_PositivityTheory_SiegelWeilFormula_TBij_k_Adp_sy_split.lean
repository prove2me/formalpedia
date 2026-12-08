-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:08:41.740464+00:00
-- url     : https://prove2.me/submissions/6cf4da1f-4bd1-419c-8e1c-eec8190ade3e

import Definitions.hex_31.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SySmulRight
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_7a.hex_42.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilTbijFrame
import Theorems.hex_af.hex_6e.Thm_PositivityTheory_SiegelWeilFormula_TBij_k_Adp_sy_add_left
import Theorems.hex_47.hex_fe.Thm_PositivityTheory_SiegelWeilFormula_TBij_k_Adp_sy_add_right
import Theorems.hex_94.hex_e7.Thm_PositivityTheory_SiegelWeilFormula_TBij_k_Adp_sy_antisymm
import Theorems.hex_cb.hex_fb.Thm_PositivityTheory_SiegelWeilFormula_TBij_k_Adp_sy_diag
import Theorems.hex_c3.hex_e6.Thm_PositivityTheory_SiegelWeilFormula_TBij_k_Adp_sy_frame
import Theorems.hex_8c.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_TBij_k_Adp_decomp
import Theorems.hex_d9.hex_8e.Thm_Formalism_CyclotomicNorms_Sqf_decomp
import Theorems.hex_4a.hex_10.Thm_GlobalTheory_ArchUniq_Coord_decomp
import Theorems.hex_4d.hex_5f.Thm_GlobalTheory_EtaProduct_decomp
import Theorems.hex_83.hex_50.Thm_GlobalTheory_FinLatHeis_decomp
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_de.hex_6e.Thm_GlobalTheory_InertSelfDual_decomp
import Theorems.hex_f2.hex_fe.Thm_GlobalTheory_LGrp_LeviDatum_decomp
import Theorems.hex_d5.hex_6c.Thm_GlobalTheory_TriangleColumns_decomp
import Theorems.hex_74.hex_6e.Thm_GlobalTheory_TriangleRows_decomp
import Theorems.hex_13.hex_ad.Thm_GlobalTheory_UnitarySwap_SelfDual_decomp
import Theorems.hex_1f.hex_cd.Thm_PI_KoszulExact_decomp
import Theorems.hex_4c.hex_db.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_decomp
import Theorems.hex_5d.hex_e6.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_add_left
import Theorems.hex_57.hex_4e.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_add_right
import Theorems.hex_0a.hex_c5.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_antisymm
import Theorems.hex_8d.hex_18.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_diag
import Theorems.hex_5b.hex_97.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_frame
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.TBij.Adp
variable (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ)
namespace PositivityTheory.SiegelWeilFormula.TBij.Adp
namespace _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp
theorem _root_.solution (w w' : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) (AE F E)) :
    _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy d w w' = _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy d (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.xs d w * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.yy d)ᵀ) w' - _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy d (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.xs d w' * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.yy d)ᵀ) w := by
  obtain ⟨Z, hZ⟩ := _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.decomp d w
  obtain ⟨Z', hZ'⟩ := _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.decomp d w'
  have a1 : _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy d w w' = _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy d (Z * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.dg d)ᵀ) w' + _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy d (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.xs d w * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.yy d)ᵀ) w' := by
    conv_lhs => rw [hZ]
    rw [_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy_add_left]
  have a2 : _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy d (Z * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.dg d)ᵀ) w' = _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy d (Z * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.dg d)ᵀ) (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.xs d w' * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.yy d)ᵀ) := by
    conv_lhs => rw [hZ']
    rw [_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy_add_right, _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy_diag, zero_add]
  have a3 : _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy d (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.xs d w' * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.yy d)ᵀ) w = _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy d (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.xs d w' * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.yy d)ᵀ) (Z * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.dg d)ᵀ) := by
    conv_lhs => rw [hZ]
    rw [_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy_add_right, _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy_frame, add_zero]
  rw [a1, a2, a3, _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.sy_antisymm d (Z * (_root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp.dg d)ᵀ)]
  ring
end _root_.PositivityTheory.SiegelWeilFormula.TBij_k.Adp
end PositivityTheory.SiegelWeilFormula.TBij.Adp
