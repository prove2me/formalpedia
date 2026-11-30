-- Prove2me | Theorems.hex_3f.hex_11.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiE_mu_Z__f6235ed6e114
-- name    : P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiE_mu_Z__f6235ed6e114
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:06.644151+00:00
-- url     : https://prove2.me/theorems/3f114671-1423-4784-bae6-a4a71369aa1d
-- title:
--   P2 M Positivity Theory Rg Ud TP Desc Restr Pphi E mu Z  f6235ed6e114: P2 M Positivity Theory Rg Ud TP Desc Restr Pphi E mu Z  f6235ed6e114
-- statement:
--   The P2 M Positivity Theory Rg Ud TP Desc Restr Pphi E mu Z  f6235ed6e114 construction uses the P2 M Positivity Theory Rg Ud TP Desc Restr Pphi E mu Z  f6235ed6e114 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/PrimIdemZ.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/PrimIdemZ.lean#L88-L93

import Definitions.hex_3a.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_FinrankImg
import Definitions.hex_b5.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PrimIdemZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiE
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
  PositivityTheory.RgUd.TP.Desc.Restr.PphiB PositivityTheory.RgUd.TP.Desc.Restr.PphiC PositivityTheory.RgUd.TP.Desc.Restr.PphiD
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiE_mu_Z__f6235ed6e114 (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : mu (Z' B Z) = mu Z := by sorry

alias «PositivityTheory».«RgUd».«TP».«Desc».«Restr».«PphiE».«mu_Z'» := P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiE_mu_Z__f6235ed6e114
