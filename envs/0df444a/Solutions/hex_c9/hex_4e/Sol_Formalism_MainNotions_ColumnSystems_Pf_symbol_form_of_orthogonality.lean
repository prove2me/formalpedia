-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.symbol_form_of_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:27:46.788688+00:00
-- url     : https://prove2.me/submissions/0da7dc22-e1b7-4259-b1e0-51a774c10068

import Definitions.hex_4e.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_WeightWLet
import Definitions.hex_ef.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FtFockZeroLeft
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
import Definitions.hex_b9.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FactorialExponentEqProd
import Definitions.hex_b3.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolFormOfOrthogonality
import Theorems.hex_60.hex_c5.Thm_Formalism_MainNotions_ColumnSystems_Pf_restSymPol_of
import Theorems.hex_fe.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_intAt
import Theorems.hex_64.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_numAt
import Theorems.hex_e7.hex_6d.Thm_Formalism_MainNotions_ColumnSystems_Pf_prodAt
import Theorems.hex_44.hex_3a.Thm_Formalism_MainNotions_ColumnSystems_Pf_zProdAt
import Theorems.hex_98.hex_4c.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_restForm_of__c5333a4781ea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hB : RestBlockForm) (h1 : ∀ C0 CE1 CE2, OrthAt C0 CE1 CE2) (h3 : RestOPlus) : RestForm :=
  restForm_of' hB h1 prodAt (restSymPol_of h3) intAt numAt zProdAt
end Formalism.MainNotions.ColumnSystems.Pf
