-- Prove2me | solution 1 for UpperTheory.Lit.Sw47.siegelWeil_fock_anisotropic_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T07:11:45.40782+00:00
-- url     : https://prove2.me/submissions/110296ad-76af-400b-997b-d25d0638686a

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_8f.hex_05.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_FockAnisoFree
import Definitions.hex_c2.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_SiegelWeilFockAnisotropicUnconditional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Sw47
namespace UpperTheory.Lit.Sw47
theorem _root_.solution (D : Formalism.BasicNotions.D7) :
    GlobalTheory.BottomRallis.SiegelWeilFockAniso D := fa D
end UpperTheory.Lit.Sw47
