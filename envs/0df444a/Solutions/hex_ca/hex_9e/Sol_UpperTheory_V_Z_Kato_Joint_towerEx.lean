-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Joint.towerEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T18:52:20.306062+00:00
-- url     : https://prove2.me/submissions/325929ba-d25b-45d1-8033-cd5a4010cf59

import Definitions.hex_e2.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_ThickFrames
import Definitions.hex_16.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsModularFunctionTowerAlgebraicCoefficientsStatement
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_TowerEx
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_04.hex_ed.Thm_GlobalTheory_T_exists_modular_function_tower_algebraic_coefficients


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Kato.Joint
namespace UpperTheory.V.Z.Kato.Joint
theorem _root_.solution :
    UpperTheory.V.Z.Kato.Joint.TowerEx := by
  intro Ω _ _ _ ε
  obtain ⟨T, -⟩ := GlobalTheory.T.exists_modular_function_tower_algebraic_coefficients Ω ε
  exact ⟨T⟩
end UpperTheory.V.Z.Kato.Joint
