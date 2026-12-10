-- Prove2me | Theorems.hex_3a.hex_2b.Thm_PositivityTheory_Rg_BcB_E2_conv_eq_ker
-- name    : PositivityTheory.Rg.BcB.E2.conv_eq_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T05:34:41.623278+00:00
-- url     : https://prove2.me/theorems/3a2b8915-273a-5825-a4de-a7553adeaf37
-- title:
--   E2: conv eq ker
-- statement:
--   The E2 construction uses the conv eq ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/ConvEqOfIsROp.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/ConvEqOfIsROp.lean#L56-L60

import Definitions.hex_d9.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_OrthogonalKeepingHolds
import Definitions.hex_ad.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_ConvEqOfIsROp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E2
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ} {ι : Type} [Fintype ι]

theorem PositivityTheory.Rg.BcB.E2.conv_eq_ker (D : Dom E a b) {Φ : Matrix ι ι (H E a b → ℂ)} (h : IsTestM Φ) {f : ι → H E a b → ℂ}
    (hc : ∀ i, Continuous (f i)) (hl : LeftInv f) (i : ι) (x : H E a b) :
    conv D.μ Φ f i x = ∑ j, ∫ y, kerH (Φ i j) x y * f j y ∂D.ν := by sorry
