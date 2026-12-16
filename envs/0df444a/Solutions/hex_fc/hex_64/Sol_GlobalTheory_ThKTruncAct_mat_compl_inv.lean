-- Prove2me | solution 1 for GlobalTheory.ThKTruncAct.mat_compl_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:32:11.96814+00:00
-- url     : https://prove2.me/submissions/2b40d913-2235-4c80-a6e8-70ebbf51dda7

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
import Theorems.hex_7f.hex_50.Thm_GlobalTheory_ThKTruncAct_mul_truncMat_sub
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_bc.hex_4c.Thm_GlobalTheory_TruncFix_mat_truncU
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul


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
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (S : Finset (Pl F)) (l : UA σ J) :
    mat ((truncU S l)⁻¹ * l)⁻¹ - 1 = (1 - idem S) • (mat l⁻¹ - 1) := by
  rw [mul_inv_rev, inv_inv, show mat (l⁻¹ * truncU S l) = mat l⁻¹ * mat (truncU S l) from rfl, mat_truncU]
  exact mul_truncMat_sub _ (Units.inv_mul l.1)
end GlobalTheory.ThKTruncAct
