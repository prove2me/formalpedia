-- Prove2me | solution 1 for GlobalTheory.HeckeEx.QFin.mulVec_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:09:54.877734+00:00
-- url     : https://prove2.me/submissions/49474073-084b-452b-8a4d-6dafa72d4f29

import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_91.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteClassesRationalIsometriesBoundedDenominato
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.HeckeEx
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeEx GlobalTheory.HeckeEx.QFin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.HeckeEx.QFin
theorem _root_.solution (g h : GL (Fin r) E) (v : Fin r → E) :
    ((g * h : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ v =
      (g : Matrix (Fin r) (Fin r) E) *ᵥ ((h : Matrix (Fin r) (Fin r) E) *ᵥ v) := by
  rw [Units.val_mul, Matrix.mulVec_mulVec]
end GlobalTheory.HeckeEx.QFin
