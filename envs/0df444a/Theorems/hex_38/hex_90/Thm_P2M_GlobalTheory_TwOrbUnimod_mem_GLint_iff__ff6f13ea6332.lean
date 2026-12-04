-- Prove2me | Theorems.hex_38.hex_90.Thm_P2M_GlobalTheory_TwOrbUnimod_mem_GLint_iff__ff6f13ea6332
-- name    : P2M_GlobalTheory_TwOrbUnimod_mem_GLint_iff__ff6f13ea6332
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:44:14.294706+00:00
-- url     : https://prove2.me/theorems/38902e7d-c60d-5fcb-87f5-4494ef8955d0
-- title:
--   P2 M Global Theory Tw Orb Unimod mem GLint iff  ff6f13ea6332: P2 M Global Theory Tw Orb Unimod mem GLint iff  ff6f13ea6332
-- statement:
--   The P2 M Global Theory Tw Orb Unimod mem GLint iff  ff6f13ea6332 construction uses the P2 M Global Theory Tw Orb Unimod mem GLint iff  ff6f13ea6332 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjIntegralIffLatticeUnimodular.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjIntegralIffLatticeUnimodular.lean#L18-L30

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_25.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjIntegralIffLatticeUnimodular
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.TwOrbUnimod
open GlobalTheory.TwOrbLat
variable {L : Type} [Field L] {a : ℕ}

theorem P2M_GlobalTheory_TwOrbUnimod_mem_GLint_iff__ff6f13ea6332 {S : Subring L} {x : GL (Fin a) L} :
    x ∈ GLint (Fin a) S ↔ (∀ i j, x.1 i j ∈ S) ∧ ∀ i j, (x⁻¹).1 i j ∈ S := by sorry

alias «GlobalTheory».«TwOrbUnimod».«mem_GLint_iff'» := P2M_GlobalTheory_TwOrbUnimod_mem_GLint_iff__ff6f13ea6332
