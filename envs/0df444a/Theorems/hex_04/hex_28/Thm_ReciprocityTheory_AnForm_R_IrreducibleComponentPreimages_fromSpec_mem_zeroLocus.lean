-- Prove2me | Theorems.hex_04.hex_28.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_fromSpec_mem_zeroLocus
-- name    : ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages.fromSpec_mem_zeroLocus
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:28:36.000115+00:00
-- url     : https://prove2.me/theorems/04281b7f-dc21-4bf4-ba51-b8410b54def8
-- title:
--   Irreducible Component Preimages: from Spec mem zero Locus
-- statement:
--   The Irreducible Component Preimages construction uses the from Spec mem zero Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ClosureFromSpecMemCompsH.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ClosureFromSpecMemCompsH.lean#L86-L88

import Definitions.hex_34.hex_dc.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_PreMemIrreducibleComponents
import Definitions.hex_78.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ClosureFromSpecMemCompsH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {W : Scheme.{0}}
variable {Z : W.IdealSheafData} {U : W.Opens} {hU : IsAffineOpen U} {y : W} {hy : y ∈ U} {n : ℕ}
  {f : Fin n → Γ(W, U)} {J : Finset (Fin n)} {q : Fin n → PrimeSpectrum Γ(W, U)}

theorem ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages.fromSpec_mem_zeroLocus (hq : ParPrimes hU hy f q) (i : Fin n) :
    hU.fromSpec (q i) ∈ W.zeroLocus {f i} := by sorry
