-- Prove2me | Theorems.hex_28.hex_75.Thm_GlobalTheory_InducedPBW_Injective_exists_rep_gl
-- name    : GlobalTheory.InducedPBW.Injective.exists_rep_gl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:07:26.191109+00:00
-- url     : https://prove2.me/theorems/2875b222-c1aa-5922-970b-a27faa1520f1
-- title:
--   Injective: exists rep gl
-- statement:
--   The Injective construction uses the exists rep gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationInjective.lean#L95-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymmetrisationInjective.lean#L95-L127

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
import Definitions.hex_8f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeSingleAdd
import Definitions.hex_5d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdXEqMonomial
import Definitions.hex_a0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UgMemSpanListProd
import Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdPLinIsHomogeneous
import Definitions.hex_e8.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationEquivariant
import Definitions.hex_35.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymmetrisationInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MvPolynomial TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InducedPBW GlobalTheory.InducedPBW.Injective
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.InducedPBW.Injective.exists_rep_gl (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (h : IsKLieAct act) :
    ∃ ρ : Ug p q →ₐ[ℂ] Module.End ℂ (MvPolynomial (PIx p q) ℂ ⊗[ℂ] V),
      (∀ x, IsKC x → ∀ v, ρ (ugι p q x) (zv 0 v) = zv 0 (act x v)) ∧
      ∀ n x, ∀ m ∈ degLt ℂ (PIx p q) V n,
        ρ (ugι p q x) m - mulLin coordP x m ∈ degLt ℂ (PIx p q) V n := by sorry
