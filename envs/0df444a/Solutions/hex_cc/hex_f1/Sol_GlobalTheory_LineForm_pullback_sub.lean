-- Prove2me | solution 1 for GlobalTheory.LineForm.pullback_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:36:52.298402+00:00
-- url     : https://prove2.me/submissions/53e4f6d0-ee64-4842-a81a-d3eba849771d

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianLineCurvature
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_T_smoothForms_calculus_holomorphicAtlas
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineForm
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
namespace GlobalTheory.LineForm
theorem _root_.solution {M' : Type} [TopologicalSpace M'] {n' : ℕ} (A' : HolAtlas M' n') (f : M' → M) (hf : A.IsHolo A' f)
    (α β : A.Fld) : A.pullback A' f (α - β) = A.pullback A' f α - A.pullback A' f β := by
  have P := ((GlobalTheory.T.smoothForms_calculus_holomorphicAtlas M n A).2.2.2.2 M' n' A' f hf).2
  rw [show α - β = α + (-1 : ℂ) • β by rw [neg_one_smul, sub_eq_add_neg], (P 0 α ((-1 : ℂ) • β)).1, (P (-1) β β).2.2.1,
    neg_one_smul, sub_eq_add_neg]
end GlobalTheory.LineForm
