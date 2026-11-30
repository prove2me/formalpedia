-- Prove2me | solution 1 for GlobalTheory.InertiaPowers.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:07:39.540021+00:00
-- url     : https://prove2.me/submissions/1832691d-26c2-475f-9ff1-bb94c73b04fe

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Theorems.hex_ac.hex_23.Thm_GlobalTheory_InertiaPowers_finiteIndex_stabilizer
import Theorems.hex_92.hex_70.Thm_GlobalTheory_InertiaPowers_cycMod_Ine_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.InertiaPowers
namespace GlobalTheory.InertiaPowers
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (A : ValuationSubring Ω), A.valuation (l : Ω) < 1 →
    ∀ F : Finset Ω, ∃ D : ℕ, 1 ≤ D ∧ ∀ (n : ℕ) (u : (ZMod (l ^ n))ˣ),
      ∃ s ∈ Ine (F := ℚ) A, (∀ x ∈ F, s x = x) ∧ cycMod ℚ Ω l n s = u ^ D := by
  intro l _ Ω _ _ _ A hA F
  let Fix : Subgroup (G ℚ Ω) := ⨅ x : F, MulAction.stabilizer (G ℚ Ω) (x : Ω)
  haveI : Fix.FiniteIndex :=
    Subgroup.finiteIndex_iInf fun x => finiteIndex_stabilizer Ω (x : Ω)
  let H : Subgroup (Ine (F := ℚ) A) := Fix.subgroupOf (Ine (F := ℚ) A)
  have hH0 : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  refine ⟨H.index, Nat.one_le_iff_ne_zero.mpr hH0, fun n u => ?_⟩
  set f := (cycMod ℚ Ω l n).comp (Ine (F := ℚ) A).subtype with hf
  have hsurj := cycMod_Ine_surjective l Ω A hA n
  have hdvd : (H.map f).index ∣ H.index := Subgroup.index_map_dvd H hsurj
  haveI : (H.map f).Normal := Subgroup.normal_of_comm _
  have hmem : u ^ H.index ∈ H.map f := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.pow_index_mem _ u) _
  obtain ⟨h, hh, hfh⟩ := hmem
  refine ⟨h, h.2, fun x hx => ?_, hfh⟩
  have hfix : (h : G ℚ Ω) ∈ Fix := hh
  have := (Subgroup.mem_iInf.mp hfix) ⟨x, hx⟩
  exact this
end GlobalTheory.InertiaPowers
