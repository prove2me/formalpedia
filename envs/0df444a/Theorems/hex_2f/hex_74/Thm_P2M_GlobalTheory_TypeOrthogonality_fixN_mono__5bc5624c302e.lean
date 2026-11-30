-- Prove2me | Theorems.hex_2f.hex_74.Thm_P2M_GlobalTheory_TypeOrthogonality_fixN_mono__5bc5624c302e
-- name    : P2M_GlobalTheory_TypeOrthogonality_fixN_mono__5bc5624c302e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:33.431996+00:00
-- url     : https://prove2.me/theorems/2f74f672-941e-5779-a31f-306eb5cf92fe
-- title:
--   P2 M Global Theory Type Orthogonality fix N mono  5bc5624c302e: P2 M Global Theory Type Orthogonality fix N mono  5bc5624c302e
-- statement:
--   The P2 M Global Theory Type Orthogonality fix N mono  5bc5624c302e construction uses the P2 M Global Theory Type Orthogonality fix N mono  5bc5624c302e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypeOrthOfAvTied.lean#L121-L122

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
import Definitions.hex_d4.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthOfAvTied
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TypeOrthogonality
open ComplexConjugate NumberField Formalism.L2 ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W]

theorem P2M_GlobalTheory_TypeOrthogonality_fixN_mono__5bc5624c302e {N M : ℕ} {f : GAf L n → W} (hf : f ∈ fixN L n W M) : f ∈ fixN L n W (N * M) := by sorry

alias «GlobalTheory».«TypeOrthogonality».«fixN_mono'» := P2M_GlobalTheory_TypeOrthogonality_fixN_mono__5bc5624c302e
