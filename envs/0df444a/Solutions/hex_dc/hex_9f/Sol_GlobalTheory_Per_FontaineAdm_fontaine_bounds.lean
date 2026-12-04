-- Prove2me | solution 1 for GlobalTheory.Per.FontaineAdm.fontaine_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:16:01.05974+00:00
-- url     : https://prove2.me/submissions/0c149042-adad-469a-b240-488fc1c8c7f3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_1b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineInequalityDcrisFiniteConcreteRings
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentsCrystallineLettersFinrank
import Definitions.hex_85.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBounds
import Theorems.hex_df.hex_dd.Thm_GlobalTheory_Per_Components_components_finrank
import Theorems.hex_15.hex_cf.Thm_GlobalTheory_Per_FontaineBound_dcris_finite_le_of_tied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.FontaineAdm
namespace GlobalTheory.Per.FontaineAdm
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.ElementDenominator.adm8 D := by
  intro D l _ K LL T
  obtain ⟨h1, h2⟩ := GlobalTheory.Per.FontaineBound.dcris_finite_le_of_tied (D.locT l) K LL T.V T.ρ
  refine ⟨⟨h1, h2⟩, fun τ => ?_⟩
  obtain ⟨hd, -⟩ := GlobalTheory.Per.Components.components_finrank l (D.loc l) (D.locA l) (D.locT l) K LL T.V T.ρ
  exact ⟨(hd τ).1, (hd τ).2.1⟩
end GlobalTheory.Per.FontaineAdm
