-- Prove2me | Theorems.hex_0c.hex_c3.Thm_GlobalTheory_Ex_QStr_chr_basis
-- name    : GlobalTheory.Ex.QStr.chr_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T13:06:28.471817+00:00
-- url     : https://prove2.me/theorems/0cc3ae17-3f20-4cbb-abce-14991a3ba2b7
-- title:
--   QStr: chr basis
-- statement:
--   The QStr construction uses the chr basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationDataTorsionStructureAlgClosed.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationDataTorsionStructureAlgClosed.lean#L65-L71

import Mathlib
import Definitions.hex_93.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_SepticCharacterInjective
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingPropertiesStatement
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.QStr
variable {X U ι : Type} [AddCommGroup X] [CommGroup U] [Fintype ι] (v : Module.Basis ι ℤ X)

theorem GlobalTheory.Ex.QStr.chr_basis (u : ι → U) (i : ι) : chr v u (Multiplicative.ofAdd (v i)) = u i := by sorry
