-- Prove2me | solution 1 for GlobalTheory.Harm.thetaLetterEquiv_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:26:45.212498+00:00
-- url     : https://prove2.me/submissions/49860631-bd21-4296-8da2-73f567f85de0

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Theorems.hex_c8.hex_d0.Thm_GlobalTheory_Harm_halfRowEquiv_invol
import Theorems.hex_ca.hex_82.Thm_GlobalTheory_Harm_typeLetterEquiv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H)
  {l : Level H} (c : Coeff l) (n : ℕ)
variable {n}
namespace GlobalTheory.Harm
theorem _root_.solution {τ : E →+* ℂ} (h : InPsi H τ)
    (i : Fin (Dw.mult (ComplexEmbedding.conjugate τ))) (k : Fin n) :
    thetaLetterEquiv Dw n ⟨ComplexEmbedding.conjugate τ, i, k⟩ =
      yVar ⟨τ, h⟩ (i.cast (mult_conjEmb_of_mem Dw h)) k := by
  unfold thetaLetterEquiv
  exact typeLetterEquiv_apply _ _ _ _ (halfRowEquiv_invol _ _ _ _ h i) k
end GlobalTheory.Harm
