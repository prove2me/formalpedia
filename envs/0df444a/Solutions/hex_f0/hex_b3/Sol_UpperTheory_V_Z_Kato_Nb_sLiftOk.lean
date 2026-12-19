-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Nb.sLiftOk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T19:18:26.6591+00:00
-- url     : https://prove2.me/submissions/0b965e90-b9c8-4b8d-9d5d-8ded8c79720f

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_b8.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_TraceHeckeCongruenceVanish
import Definitions.hex_03.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_LiftOk
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_3e.hex_a2.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_Tri_ne
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_45.hex_82.Thm_UpperTheory_Kd_K4_liftH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4 UpperTheory.V.Z.Kato.Nb
namespace UpperTheory.V.Z.Kato.Nb
theorem _root_.solution :
    UpperTheory.V.Z.Kato.Nb.SLiftOk := by
  intro Ω _ _ _ ε X l _ N w _ hl hc hw
  have h : ∃ c, LiftsWith X l N w c :=
    UpperTheory.Kd.K4.liftH ε X l N w hl (Nat.pos_of_ne_zero (NeZero.ne N)) hc hw
  exact Classical.epsilon_spec h
end UpperTheory.V.Z.Kato.Nb
