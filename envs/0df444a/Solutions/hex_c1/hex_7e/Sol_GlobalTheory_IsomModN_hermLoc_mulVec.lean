-- Prove2me | solution 1 for GlobalTheory.IsomModN.hermLoc_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:55:50.106234+00:00
-- url     : https://prove2.me/submissions/f6ff8915-7863-488d-be9b-0d3f3580281c

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsIsometryModPrimePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open IsDedekindDomain GlobalTheory.SelfDualGenus
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IsomModN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (G : Matrix (Fin r) (Fin r) E)
namespace GlobalTheory.IsomModN
theorem _root_.solution {G' : Matrix (Fin r) (Fin r) E} {γ : Matrix (Fin r) (Fin r) (LocAlg v)}
    (h : G'.map (locEmb v) = γᵀ * G.map (locEmb v) * γ.map (locConj v)) (x y : Fin r → LocAlg v) :
    hermLoc v G (γ *ᵥ x) (γ *ᵥ y) = hermLoc v G' x y := by
  have : (fun i => locConj v ((γ *ᵥ y) i)) = γ.map (locConj v) *ᵥ fun i => locConj v (y i) :=
    funext fun i => RingHom.map_mulVec (locConj v) γ y i
  rw [hermLoc, hermLoc, this, h, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
end GlobalTheory.IsomModN
