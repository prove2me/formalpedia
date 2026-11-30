-- Prove2me | Theorems.hex_3f.hex_a3.Thm_GroundTheory_Automorphic_intBasis_smul_mem_adelicLattice
-- name    : GroundTheory.Automorphic.intBasis_smul_mem_adelicLattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:13:18.27815+00:00
-- url     : https://prove2.me/theorems/3fa35e1f-b63e-523b-b7c9-09cf016616b6
-- title:
--   Automorphic: int Basis smul mem adelic Lattice
-- statement:
--   The Automorphic construction uses the int Basis smul mem adelic Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Finiteness.lean#L101-L105

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
omit [Fintype κ] [DecidableEq κ]

theorem GroundTheory.Automorphic.intBasis_smul_mem_adelicLattice {b : Basis κ K E}
    {g : unitaryPoints K E H (FinAdele K)} {x : ι → K ⊗[K] E} (hx : x ∈ adelicLattice b H g)
    (s : IntBasisIdx K) : (integralBasis K s) • x ∈ adelicLattice b H g := by sorry
