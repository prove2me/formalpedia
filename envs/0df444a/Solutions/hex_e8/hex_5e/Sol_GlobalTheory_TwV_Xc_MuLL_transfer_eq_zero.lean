-- Prove2me | solution 1 for GlobalTheory.TwV.Xc.MuLL.transfer_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:55:21.366153+00:00
-- url     : https://prove2.me/submissions/6d6a8dde-d0b2-4aac-9e8c-0186641c557b

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_e0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormOneIdeleOrderOneTrivialElsewhere
import Definitions.hex_e7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GidxFacts
import Definitions.hex_2f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterFiniteIdeleEqProdValuesZpowStatement
import Definitions.hex_85.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdeleIsoComponentZeroOfInfinitelyDivisibleStatement
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatMulDivPowMemIntegralFiniteAdeleStatement
import Definitions.hex_a0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsH90EqOneOffOfNormOneAtSplitPlaceStatement
import Definitions.hex_d3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNatCastCoprimeMemHeightOneSpectrumStatement
import Definitions.hex_5b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterUniformizingIdeleMemCoeffField
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_87.hex_c2.Thm_GlobalTheory_T_finiteAdele_iso_component_zero_of_infinitely_divisible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.MuLL
namespace GlobalTheory.TwV.Xc.MuLL
theorem _root_.solution {F E F' E' : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Field F'] [NumberField F'] [Field E'] [NumberField E'] [Algebra F' E']
    (iE : E' ≃+* E) (iA : AfE F' E' ≃+* AfE F E) (hrat : ∀ x : E', iA (x ⊗ₜ[F'] 1) = iE x ⊗ₜ[F] 1)
    (hint : ∀ y, iA y ∈ RInt F E ↔ y ∈ RInt F' E')
    (ι : AfE F' E' ≃+* FiniteAdeleRing (𝓞 E') E') (hι : GlobalTheory.TwU.IsAdIso ι)
    (z : AfE F E) (ℓ D : ℕ) (hℓ : 0 < ℓ) (hD : 0 < D)
    (hz : ∀ n : ℕ, (((D : E) / (ℓ : E) ^ n) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F)) * z ∈ RInt F E)
    (P : HeightOneSpectrum (𝓞 E')) (hP : ((ℓ : ℕ) : 𝓞 E') ∈ P.asIdeal) :
    ι (iA.symm z) P = 0 :=
  GlobalTheory.T.finiteAdele_iso_component_zero_of_infinitely_divisible iE iA hrat hint ι hι z ℓ D hℓ hD hz P hP
end GlobalTheory.TwV.Xc.MuLL
