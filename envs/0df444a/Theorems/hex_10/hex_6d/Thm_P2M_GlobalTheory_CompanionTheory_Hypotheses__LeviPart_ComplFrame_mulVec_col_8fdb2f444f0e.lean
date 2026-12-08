-- Prove2me | Theorems.hex_10.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ComplFrame_mulVec_col_8fdb2f444f0e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ComplFrame_mulVec_col_8fdb2f444f0e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T22:11:49.719889+00:00
-- url     : https://prove2.me/theorems/106dbf54-678a-5e27-b065-152280c5d6cd
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Compl Frame mul Vec col 8fdb2f444f0e: P2 M Global Theory Companion Theory Hypotheses  Levi Part Compl Frame mul Vec col 8fdb2f444f0e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Compl Frame mul Vec col 8fdb2f444f0e construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Compl Frame mul Vec col 8fdb2f444f0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicCharacterLocalNontrivial.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicCharacterLocalNontrivial.lean#L91-L92

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormBlockEmbLeftInvariant
import Definitions.hex_5e.hex_31.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_WittDecompositionZeroSectionEmbedEqOne
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_f5.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterLocalNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.ComplFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n m : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin m) E} {C : GL (Fin n) E}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ComplFrame_mulVec_col_8fdb2f444f0e {p q : Type} [Fintype q] {R : Type} [CommRing R] (A : Matrix p q R) {s : Type} (Z : Matrix q s R) (j : s)
    (l : p) : (A *ᵥ fun k => Z k j) l = (A * Z) l j := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«ComplFrame».«mulVec_col» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ComplFrame_mulVec_col_8fdb2f444f0e
