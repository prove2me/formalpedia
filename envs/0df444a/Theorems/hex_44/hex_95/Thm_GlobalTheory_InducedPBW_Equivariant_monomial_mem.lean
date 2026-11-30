-- Prove2me | Theorems.hex_44.hex_95.Thm_GlobalTheory_InducedPBW_Equivariant_monomial_mem
-- name    : GlobalTheory.InducedPBW.Equivariant.monomial_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:07:22.427132+00:00
-- url     : https://prove2.me/theorems/449545b5-55ef-5a5e-8ae0-8c1e65ca40a9
-- title:
--   Equivariant: monomial mem
-- statement:
--   The Equivariant construction uses the monomial mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationEquivariant.lean#L155-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationEquivariant.lean#L155-L166

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.InducedPBW
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Equivariant
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p q : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V)

theorem GlobalTheory.InducedPBW.Equivariant.monomial_mem (h : SymbolCongr act) {Y : Mat p q} (hY : IsKC Y) (v : V)
    (α : PIx p q →₀ ℕ) :
    cls act v (symU p q (kOnS Y (MvPolynomial.monomial α 1))) +
      cls act (act Y v) (symU p q (MvPolynomial.monomial α 1)) -
      cls act v (ugι p q Y * symU p q (MvPolynomial.monomial α 1)) ∈
        indFlt act (Finsupp.toMultiset α).toList.length := by sorry
