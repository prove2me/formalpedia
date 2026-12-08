-- Prove2me | Theorems.hex_44.hex_49.Thm_GlobalTheory_T_typePrimePlace_mem_or_conj_genusTypePlaceSet
-- name    : GlobalTheory.T.typePrimePlace_mem_or_conj_genusTypePlaceSet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:20:45.06449+00:00
-- url     : https://prove2.me/theorems/44490c4c-3942-5a16-a0bd-55730121de45
-- title:
--   T: type Prime Place mem or conj genus Type Place Set
-- statement:
--   The T construction uses the type Prime Place mem or conj genus Type Place Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TypePrimePlaceMemOrConjGenusTypePlaceSetStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TypePrimePlaceMemOrConjGenusTypePlaceSetStatement.lean#L10-L11

import Mathlib
import Definitions.hex_00.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypePrimePlaceMemOrConjGenusTypePlaceSet
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypePrimePlaceMemOrConjGenusTypePlaceSetStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV Formalism.L2.SG.InstExistsPf GlobalTheory.FlagBasis
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.typePrimePlace_mem_or_conj_genusTypePlaceSet : ∀ (D : D7) (Pg : Finset (Pl D.host.E)), GlobalTheory.Core.Mi.IsTypePlaces Pg → ∀ Q : Pl D.host.E, ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ Q.asIdeal → ∃ PP ∈ Pg, Q = PP ∨ ∀ s : Formalism.L2.Herm.intAf D.host.F D.host.E, (resS D.host.F Q s = 0 ↔ resS D.host.F PP (sigInt (instOf D) s) = 0) := by sorry
