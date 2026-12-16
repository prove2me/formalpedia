-- Prove2me | Theorems.hex_3e.hex_29.Thm_GlobalTheory_ThKEvKernel_exists_lattice
-- name    : GlobalTheory.ThKEvKernel.exists_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:12:29.773566+00:00
-- url     : https://prove2.me/theorems/3e299955-b679-5250-b737-d2f7fda12369
-- title:
--   Th KEv Kernel: exists lattice
-- statement:
--   The Th KEv Kernel construction uses the exists lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairHypPlaneSplit.lean#L35-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairHypPlaneSplit.lean#L35-L93

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
import Definitions.hex_7b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPairSelfDualLatticeIsotropic
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_e6.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneConstant
import Definitions.hex_e3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionStatement
import Definitions.hex_20.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairLocalFactorStatement
import Definitions.hex_34.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEtaStatement
import Definitions.hex_09.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneSeesawStatement
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_4a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairHypPlaneSplit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b3.hex_56.Thm_GlobalTheory_Mem_VolExists_exists_lattice
import Theorems.hex_fe.hex_9c.Thm_GlobalTheory_TruncKer_exists_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThKEvKernel
open GlobalTheory.KTowerPlane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThKEvKernel.exists_lattice {B : Base F E} (hB : B.IsGood σ) {n : ℕ} {Y : Spc F E n} {r s : ℕ} (hY : Y.IsHerm σ B r s)
    (x y : Fin n → E) (hxx : form σ Y.J x x = 0) (hyy : form σ Y.J y y = 0) (hxy : form σ Y.J x y = 1) :
    ∃ L : Submodule (𝓞 E) (Fin n → E), L.IsLattice E ∧ (∀ z, z ∈ L ↔ ∀ t ∈ L, IsIntegral ℤ (form σ Y.J z t)) ∧
      ∀ z ∈ L, form σ Y.J z y • x ∈ L ∧ form σ Y.J z x • y ∈ L := by sorry
