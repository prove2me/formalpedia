-- Prove2me | Theorems.hex_08.hex_e9.Thm_P2M_PositivityTheory_RgGu_NR_ConjProd_semiInv_apply__ade3b8d60c6c
-- name    : P2M_PositivityTheory_RgGu_NR_ConjProd_semiInv_apply__ade3b8d60c6c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:33:07.163771+00:00
-- url     : https://prove2.me/theorems/08e97148-dd9b-523d-9938-fce5ee17861a
-- title:
--   P2 M Positivity Theory Rg Gu NR Conj Prod semi Inv apply  ade3b8d60c6c: P2 M Positivity Theory Rg Gu NR Conj Prod semi Inv apply  ade3b8d60c6c
-- statement:
--   The P2 M Positivity Theory Rg Gu NR Conj Prod semi Inv apply  ade3b8d60c6c construction uses the P2 M Positivity Theory Rg Gu NR Conj Prod semi Inv apply  ade3b8d60c6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ConjProd.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/ConjProd.lean#L29-L31

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_22.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR PositivityTheory.RgGu.NR.ConjProd

theorem P2M_PositivityTheory_RgGu_NR_ConjProd_semiInv_apply__ade3b8d60c6c {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (φ : X →ₛₗ[starRingEnd ℂ] Y) (hφ : Function.Bijective φ) (x : X) : semiInv φ hφ (φ x) = x := by sorry

alias «PositivityTheory».«RgGu».«NR».«ConjProd».«semiInv_apply'» := P2M_PositivityTheory_RgGu_NR_ConjProd_semiInv_apply__ade3b8d60c6c
