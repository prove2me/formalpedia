-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.compat_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:38:00.085527+00:00
-- url     : https://prove2.me/submissions/dd736b97-4614-4925-9ffb-ec745f5dedb3

import Definitions.hex_12.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFPlain
import Definitions.hex_c5.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LogarithmCompat
import Definitions.hex_da.hex_31.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFIncl
import Definitions.hex_cb.hex_47.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocTied6OfCmp
import Definitions.hex_76.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonOfComparison
import Definitions.hex_ec.hex_44.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonFromAlternative
import Theorems.hex_63.hex_a0.Thm_Formalism_BasicNotions_CmpTie_ainf_to_crystalline_compat
import Theorems.hex_5f.hex_ef.Thm_Formalism_BasicNotions_CmpTie_crystalline_deRham_inclusion_compat
import Theorems.hex_25.hex_4d.Thm_Formalism_BasicNotions_CmpTie_deRham_plus_algebraMap_compat
import Theorems.hex_23.hex_d0.Thm_Formalism_BasicNotions_CmpTie_filtration_deRham_compat
import Theorems.hex_2f.hex_26.Thm_Formalism_BasicNotions_CmpTie_frobenius_crystalline_compat
import Theorems.hex_fc.hex_a7.Thm_Formalism_BasicNotions_CmpTie_galois_action_crystalline_compat
import Theorems.hex_5a.hex_00.Thm_Formalism_BasicNotions_CmpTie_galois_action_deRham_compat
import Theorems.hex_db.hex_6a.Thm_Formalism_BasicNotions_CmpTie_integer_to_crystalline_compat
import Theorems.hex_bd.hex_bc.Thm_Formalism_BasicNotions_CmpTie_integer_to_deRham_compat
import Theorems.hex_a7.hex_ca.Thm_Formalism_BasicNotions_CmpTie_logarithm_compat
import Theorems.hex_bc.hex_0c.Thm_Formalism_BasicNotions_CmpTie_theta_deRham_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
namespace Formalism.BasicNotions.CmpTie
theorem _root_.solution (l : ℕ) [Fact l.Prime] : Compat l (equivCrystalline l) (equivDeRham l) (equivDeRhamPlus l) :=
  ⟨integer_to_crystalline_compat l, integer_to_deRham_compat l, deRham_plus_algebraMap_compat l, theta_deRham_compat l, galois_action_crystalline_compat l, galois_action_deRham_compat l, frobenius_crystalline_compat l, crystalline_deRham_inclusion_compat l, filtration_deRham_compat l, fun AI y => logarithm_compat l AI y,
    ainf_to_crystalline_compat l⟩
end Formalism.BasicNotions.CmpTie
