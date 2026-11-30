-- Prove2me | Theorems.hex_3b.hex_5f.Thm_ReciprocityTheory_PGsh_Up_UnitVectorPowers_res_bR
-- name    : ReciprocityTheory.PGsh.Up.UnitVectorPowers.res_bR
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:17:58.545447+00:00
-- url     : https://prove2.me/theorems/3b5f30ac-5282-408c-b74f-bc56a4760561
-- title:
--   Unit Vector Powers: res b R
-- statement:
--   The Unit Vector Powers construction uses the res b R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/FormMonomialUnitVector.lean#L64-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/FormMonomialUnitVector.lean#L64-L102

import Definitions.hex_65.hex_54.Def_ReciprocityTheory_DualLattices_ProdPowUnitVectorVal
import Definitions.hex_98.hex_e7.Def_ReciprocityTheory_DualLattices_FormMonomialUnitVector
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
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Up.UnitVectorPowers
open ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up.FrobeniusValuationMatrix
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {C : Type} [Field C] {v : Valuation C NNReal} {R : Type}
  [CommRing R] [Algebra R C] [Algebra ℤ_[p] R] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R} {H : HodgeTateDatum p g v R O σ cp} {U : UnramData p g v R O σ cp H}
  {X : Fin U.m → NNReal}
variable [IsLocalRing R] [CharP (IsLocalRing.ResidueField R) p]

theorem ReciprocityTheory.PGsh.Up.UnitVectorPowers.res_bR (hv : v.Integers R) (hp1 : v (algebraMap R C (p : R)) < 1) (D : Lifts H U X)
    (j l : Ix g) : IsLocalRing.residue R (bR hv D j (e1 l)) = Mk D j l := by sorry
