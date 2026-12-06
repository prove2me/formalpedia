-- Prove2me | solution 2 for Formalism.L2.KerInert.locInv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:52.50293+00:00
-- url     : https://prove2.me/submissions/2f26a0d6-bd4f-494a-80bc-436a53764b55

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_f2.hex_3c.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_locInv_core
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_07.hex_0d.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_card_le
import Theorems.hex_ef.hex_77.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_exists_coeffs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open ThetaInverseLemmas
namespace Formalism.L2.KerInert
theorem _root_.solution (hU : UnitSubstLoc) : LocInv := by
  intro D cc δ hcc hδ p _ hp5 hin lam σ hσ N N' Y r r' v v' F hv hv' hI
  obtain ⟨b, A, hbL, hA, hdet, hAu, hvA⟩ := hv
  obtain ⟨b', A', hb'L, hA', hdet', hA'u, hvA'⟩ := hv'
  have hp : p.Prime := Fact.out
  obtain ⟨Q, hQK, hQp, hb'⟩ := IntegralOrthonormalChange.exists_coeffs D hp hbL hb'L
  obtain ⟨Q', hQK', -, hbb⟩ := IntegralOrthonormalChange.exists_coeffs D hp hb'L hbL
  have hrr : r' = r :=
    le_antisymm (IntegralOrthonormalChange.card_le D Q hQK hb'L.1 hb') (IntegralOrthonormalChange.card_le D Q' hQK' hbL.1 hbb)
  subst hrr
  exact locInv_core hU D cc δ hcc hδ p hp5 hin lam σ hσ b b' A A' Q hQK hQp hb' hA hA' hdet hAu hA'u v v'
    hvA hvA' F hI
end Formalism.L2.KerInert
