-- Prove2me | solution 1 for GlobalTheory.KTypeFin.kInf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:24.152043+00:00
-- url     : https://prove2.me/submissions/65b18307-ac4c-446b-8a13-05fb3e33a069

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_60.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumFiniteDimensionalOrbit
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_52.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedInvariantHermitianFormStatement
import Definitions.hex_1c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveFormOrthonormalBasisUnitaryStatement
import Definitions.hex_d5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimFunctionalPointEvaluationsStatement
import Definitions.hex_2d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalInvariance
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_91.hex_52.Thm_GlobalTheory_BesselChar_StrictUp_mul_left
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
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
open GlobalTheory GlobalTheory.KTypeFin
namespace GlobalTheory.KTypeFin
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d : ℕ}
    {W : Spc F E d} {τ : ∀ w : InfinitePlace F, EmbOver E w} {k k' : UA σ W.J} (hk : k ∈ KInf σ W τ)
    (hk' : k' ∈ KInf σ W τ) : k * k' ∈ KInf σ W τ := by
  have e0 : mat (k * k') = mat k * mat k' := rfl
  refine ⟨fun u hu => ?_, fun w => ?_⟩
  · have h1 : u • (mat k - 1) = 0 := hk.1 u hu
    have h2 : u • (mat k' - 1) = 0 := hk'.1 u hu
    have e : mat (k * k') - 1 = (mat k - 1) * mat k' + (mat k' - 1) := by
      rw [e0]; noncomm_ring
    show u • (mat (k * k') - 1) = 0
    rw [e, smul_add, ← Matrix.smul_mul, h1, h2, zero_mul, add_zero]
  · rw [e0, Matrix.map_mul]
    exact (hk.2 w).mul_left (hk'.2 w)
end GlobalTheory.KTypeFin
