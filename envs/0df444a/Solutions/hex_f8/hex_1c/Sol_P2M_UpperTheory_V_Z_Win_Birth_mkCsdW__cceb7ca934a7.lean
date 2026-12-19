-- Prove2me | solution 1 for P2M_UpperTheory_V_Z_Win_Birth_mkCsdW__cceb7ca934a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T04:20:10.826275+00:00
-- url     : https://prove2.me/submissions/1c8cfaea-3fac-4bc1-a45d-71500c0ec825

import Definitions.hex_51.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_ThruBad
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_IsAutCsdA
import Definitions.hex_d0.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_QuadraticInductionGL2Alt
import Definitions.hex_70.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_AutomorphyRankFourPolarizedAlt
import Definitions.hex_6c.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_PrimeIndexConstruction_RankFourAutomorphyOfTensor
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S2 UpperTheory.V.Sd.S3 UpperTheory.V.Cu
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Win UpperTheory.V.Z.Win.Birth
namespace UpperTheory.V.Z.Win.Birth
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ} [IsCMField F]
    {ι : Qbar l ≃+* ℂ} {r : G F Ω →* GL (Fin n) (Qbar l)} (h : UpperTheory.GalN.V.AutCsd0 ι r) (u : Continuous r → WitA ι r) : IsAutCsdA ι r := ⟨h, u⟩
end UpperTheory.V.Z.Win.Birth
