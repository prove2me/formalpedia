-- Prove2me | Theorems.hex_0d.hex_59.Thm_P2M_LateralTheory_EtaleFoundations_ev_res__b055ea6937e4
-- name    : P2M_LateralTheory_EtaleFoundations_ev_res__b055ea6937e4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:55:54.102586+00:00
-- url     : https://prove2.me/theorems/0d59c905-575b-5484-b887-4ee70921d968
-- title:
--   P2 M Lateral Theory Etale Foundations ev res  b055ea6937e4: P2 M Lateral Theory Etale Foundations ev res  b055ea6937e4
-- statement:
--   The P2 M Lateral Theory Etale Foundations ev res  b055ea6937e4 construction uses the P2 M Lateral Theory Etale Foundations ev res  b055ea6937e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CcAwFlipPf.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CcAwFlipPf.lean#L24-L32

import Definitions.hex_24.hex_b4.Def_Development_EtaleCohomology_TateTwists_CcCupFlipPf
import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_73.hex_88.Def_Development_EtaleCohomology_TateTwists_EtaleFreeModuleCohomologyHomOfComponents
import Definitions.hex_11.hex_cb.Def_Development_EtaleCohomology_TateTwists_EtaleCochainComplexBasicPropertiesOfComponents
import Definitions.hex_99.hex_eb.Def_Development_EtaleCohomology_TateTwists_EtaleEvaluationMapConstructionOfComponents
import Definitions.hex_0c.hex_3b.Def_Development_EtaleCohomology_TateTwists_CcAwFlipPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem P2M_LateralTheory_EtaleFoundations_ev_res__b055ea6937e4 {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (α : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E p U) :
    Sec.res g (ev α p s h U x) = ev α p s h V (x.res g) := by sorry

alias «LateralTheory».«EtaleFoundations».«ev_res'» := P2M_LateralTheory_EtaleFoundations_ev_res__b055ea6937e4
