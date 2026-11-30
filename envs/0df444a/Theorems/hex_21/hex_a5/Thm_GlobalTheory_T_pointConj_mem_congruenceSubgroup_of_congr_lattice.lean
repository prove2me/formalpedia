-- Prove2me | Theorems.hex_21.hex_a5.Thm_GlobalTheory_T_pointConj_mem_congruenceSubgroup_of_congr_lattice
-- name    : GlobalTheory.T.pointConj_mem_congruenceSubgroup_of_congr_lattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:49:12.439987+00:00
-- url     : https://prove2.me/theorems/21a5f578-ed5a-5a4d-a3d0-6e19cb741dd1
-- title:
--   T: point Conj mem congruence Subgroup of congr lattice
-- statement:
--   The T construction uses the point Conj mem congruence Subgroup of congr lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PointConjMemCongruenceSubgroupOfCongrLatticeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PointConjMemCongruenceSubgroupOfCongrLatticeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PointConjMemCongruenceSubgroupOfCongrLattice
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PointConjMemCongruenceSubgroupOfCongrLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pointConj_mem_congruenceSubgroup_of_congr_lattice : ∀ (I : AutInst) (x a : I.GA) (g : ℕ) (γ : GL (Fin I.n) I.E), I.fmat a.2 = (γ : Matrix (Fin I.n) (Fin I.n) I.E).map (Formalism.UG.inclE (F := I.F) (Af I.F)) → (∀ y ∈ lamX I x, ∃ z ∈ lamX I x, ((γ : Matrix (Fin I.n) (Fin I.n) I.E) - 1) *ᵥ y = (g : I.E) • z) → (∀ y ∈ lamX I x, ((γ⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ y ∈ lamX I x) → (x⁻¹ * a * x).2 ∈ I.Kg g := by sorry
