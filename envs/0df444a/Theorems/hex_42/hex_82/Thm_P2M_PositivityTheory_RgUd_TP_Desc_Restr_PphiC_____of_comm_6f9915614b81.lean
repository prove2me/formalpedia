-- Prove2me | Theorems.hex_42.hex_82.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_____of_comm_6f9915614b81
-- name    : P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_____of_comm_6f9915614b81
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:46:39.478597+00:00
-- url     : https://prove2.me/theorems/42826e6b-6618-5afb-899c-f85bf7745bb5
-- title:
--   P2 M Positivity Theory Rg Ud TP Desc Restr Pphi C     of comm 6f9915614b81: P2 M Positivity Theory Rg Ud TP Desc Restr Pphi C     of comm 6f9915614b81
-- statement:
--   The P2 M Positivity Theory Rg Ud TP Desc Restr Pphi C     of comm 6f9915614b81 construction uses the P2 M Positivity Theory Rg Ud TP Desc Restr Pphi C     of comm 6f9915614b81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/PowCardEqZero.lean#L31-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/FiniteDimensionalDescent/RestrictedCharpolys/PowCardEqZero.lean#L31-L52

import Definitions.hex_4a.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_ContinuousEF
import Definitions.hex_ab.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PowCardEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiC
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
  PositivityTheory.RgUd.TP.Desc.Restr.PphiB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]

theorem P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_____of_comm_6f9915614b81 (y : Matrix (Fin (n * d)) (Fin (n * d)) k)
    (hy : ∀ b : k, φ B (algebraMap k _ b) * y = y * φ B (algebraMap k _ b)) : φ B (ψ B y) = y := by sorry

alias «PositivityTheory».«RgUd».«TP».«Desc».«Restr».«PphiC».«φ_ψ_of_comm» := P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_____of_comm_6f9915614b81
