-- Prove2me | Theorems.hex_06.hex_bc.Thm_P2M_GlobalTheory_EtC_OpComp_ev_comp_ofHom__1f72c68de9c8
-- name    : P2M_GlobalTheory_EtC_OpComp_ev_comp_ofHom__1f72c68de9c8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:13:16.793163+00:00
-- url     : https://prove2.me/theorems/06bc0807-0b76-5ce5-97f4-30ac67e96bfa
-- title:
--   P2 M Global Theory Et C Op Comp ev comp of Hom  1f72c68de9c8: P2 M Global Theory Et C Op Comp ev comp of Hom  1f72c68de9c8
-- statement:
--   The P2 M Global Theory Et C Op Comp ev comp of Hom  1f72c68de9c8 construction uses the P2 M Global Theory Et C Op Comp ev comp of Hom  1f72c68de9c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SheafComplexSemilinearMapCompBijective.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SheafComplexSemilinearMapCompBijective.lean#L11-L15

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_e9.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexSemilinearMapCompBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.OpComp

theorem P2M_GlobalTheory_EtC_OpComp_ev_comp_ofHom__1f72c68de9c8 {R : Type} [CommRing R] {E : Spc} {I K : Cx R} {n : ℤ} (α : Cochain ((chains R).obj E) I n)
    (u : I ⟶ K) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev (α.comp (Cochain.ofHom u) (add_zero n)) p s h U x = Sec.map (u.f s) (ev α p s h U x) := by sorry

alias «GlobalTheory».«EtC».«OpComp».«ev_comp_ofHom'» := P2M_GlobalTheory_EtC_OpComp_ev_comp_ofHom__1f72c68de9c8
