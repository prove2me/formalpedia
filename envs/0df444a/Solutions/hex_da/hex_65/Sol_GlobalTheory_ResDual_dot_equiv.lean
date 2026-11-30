-- Prove2me | solution 1 for GlobalTheory.ResDual.dot_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:50:50.371789+00:00
-- url     : https://prove2.me/submissions/eece55c5-8baf-4037-a110-7da126d17276

import Mathlib
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityFiniteDiscreteModulesStatement
import Definitions.hex_09.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemDualBlochKatoOfOrthogonalResidualStatement
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBlochKatoLatticeDualOrthogonalStatement
import Definitions.hex_d0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBaseChangeCoefficientFieldStatement
import Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetupStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_6a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerFinrankEqDual
import Theorems.hex_6f.hex_02.Thm_GlobalTheory_ResDual_red_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_4e.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_Tgl_coe
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_ResOrth_red_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
open GlobalTheory GlobalTheory.ResDual
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.ResDual
theorem _root_.solution {i : X.Tw} {s : X.Sig i} (K : Type) [Field K] [Algebra (X.O0 i) K] {ρ : GE N →* GL (Fin D.R.r) (X.O0 i)}
    (hρ : IsDual i s ρ) (g : GE N) (x y : Fin D.R.r → K) :
    dotProductBilin K K (red i K (Tgl i s) g x) (red i K ρ g y) =
      algebraMap (X.O0 i) K ((eps0 X i g : (X.O0 i)ˣ) : X.O0 i) * dotProductBilin K K x y := by
  have h3 : IsUnit (Tmat i s g).det := by
    rw [← Tgl_coe]; exact Matrix.isUnits_det_units _
  rw [red_apply, red_apply, hρ, Tgl_coe, Tdual, dotProductBilin_apply_apply, dotProductBilin_apply_apply,
    Matrix.map_smul' _ _ _ (map_mul _), Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.transpose_map,
    Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul,
    Matrix.nonsing_inv_mul _ h3, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, dotProduct_comm]
end GlobalTheory.ResDual
