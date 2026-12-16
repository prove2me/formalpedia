-- Prove2me | solution 1 for GlobalTheory.ThKTruncAct.lat_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:42:30.634053+00:00
-- url     : https://prove2.me/submissions/d4a91d7e-6a10-4dd5-9b0a-b0264b66aebe

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_f8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatLevel
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicElementPlaceFactorization
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenPlacesStableStatement
import Definitions.hex_e5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataPlacesUnramified
import Theorems.hex_8a.hex_67.Thm_GlobalTheory_ThKTruncAct_mat_compl
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_ThKTruncAct_mat_compl_inv
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_74.hex_4a.Thm_GlobalTheory_AdelicPlaceDecomp_mul_transpose_mem_iff
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_9a.hex_b5.Thm_GlobalTheory_TruncFix_liftV_mul_idem
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThKTruncAct
open GlobalTheory.TruncFix
open scoped Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThKTruncAct
theorem _root_.solution {n d : ℕ} (X : Spc F E n) (Y : Spc F E d) {S : Finset (Pl F)} {w : Pl F} (hw : w ∉ S) (l : UA σ Y.J)
    (hl : ∀ γ, γ * (mat l)ᵀ ∈ latAtV X Y w ↔ γ ∈ latAtV X Y w) (γ : Matrix (Fin n) (Fin d) (AE F E)) :
    γ * (mat ((truncU S l)⁻¹ * l))ᵀ ∈ latAtV X Y w ↔ γ ∈ latAtV X Y w := by
  have hs : (1 - idem S) * GlobalTheory.UnitaryPlaceSplit.idemAt w = GlobalTheory.UnitaryPlaceSplit.idemAt w := by
    have h0 : GlobalTheory.UnitaryPlaceSplit.idemAt w * idem S = 0 := liftV_mul_idem hw
    rw [sub_mul, one_mul, mul_comm, h0, sub_zero]
  refine GlobalTheory.AdelicPlaceDecomp.mul_transpose_mem_iff X Y w hs (mat_compl S l) (mat_compl_inv S l)
    (Units.inv_mul ((truncU S l)⁻¹ * l).1) (fun δ hδ => (hl δ).2 hδ) (fun δ hδ => (hl _).1 ?_) γ
  have h1 : mat l * mat l⁻¹ = 1 := Units.mul_inv l.1
  rwa [Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.mul_one]
end GlobalTheory.ThKTruncAct
