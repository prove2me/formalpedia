-- Prove2me | solution 1 for Formalism.L2.AlgTh.ImageLatticeRepresentatives.not_dvd_relIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:23:01.778538+00:00
-- url     : https://prove2.me/submissions/df5a7a80-8bb0-4a70-9043-129bb3c02aa3

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh.ImageLatticeRepresentatives
variable {V : Type} [AddCommGroup V]
namespace Formalism.L2.AlgTh.ImageLatticeRepresentatives
theorem _root_.solution {A B C : AddSubgroup V} (p : ℕ) [hp : Fact p.Prime]
    (hAB : ¬ p ∣ relIdx A B) (hBC : ¬ p ∣ relIdx B C) (hAC : relIdx A C ≠ 0) : ¬ p ∣ relIdx A C := by
  intro hdvd
  have hc : relIdx A C = Nat.card (C ⧸ A.addSubgroupOf C) := rfl
  have hfin : Finite (C ⧸ A.addSubgroupOf C) := Nat.finite_of_card_ne_zero (hc ▸ hAC)
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' (G := C ⧸ A.addSubgroupOf C) p (hc ▸ hdvd)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  have h1 : relIdx B C • (y : V) ∈ B := AddSubgroup.nsmul_relIndex_mem B y.2
  have h2 : relIdx A B • (relIdx B C • (y : V)) ∈ A := AddSubgroup.nsmul_relIndex_mem A h1
  have h3 : (relIdx A B * relIdx B C) • (QuotientAddGroup.mk y : C ⧸ A.addSubgroupOf C) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.coe_nsmul, mul_smul]
    exact h2
  have h4 := addOrderOf_dvd_of_nsmul_eq_zero h3
  rw [hq] at h4
  rcases (Nat.Prime.dvd_mul hp.out).1 h4 with h | h
  · exact hAB h
  · exact hBC h
end Formalism.L2.AlgTh.ImageLatticeRepresentatives
