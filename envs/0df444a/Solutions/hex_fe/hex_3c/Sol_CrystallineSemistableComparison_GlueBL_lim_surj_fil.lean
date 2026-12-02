-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueBL.lim_surj_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:43:32.975863+00:00
-- url     : https://prove2.me/submissions/3ed066c9-6d05-4387-ad8e-fe27a24ca046

import Mathlib
import Definitions.hex_02.hex_71.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimAlg
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_06.hex_6d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_LimSurjFil
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueBL
variable {R : Type} [CommRing R]
variable {Γ Γ' : Type} {S S' : ℕ → Sys.{1} R} {σ : Γ → R →+* R} {σ' : Γ' → R →+* R}
  {act : ∀ j g, Sys.Hom (S j) (S j) (σ g)} {act' : ∀ j g, Sys.Hom (S' j) (S' j) (σ' g)}
  {one : ∀ n, (S 0).M n} {one' : ∀ n, (S' 0).M n}
  {cup : ∀ n i j, (S i).M n → (S j).M n → (S (i + j)).M n} {cup' : ∀ n i j, (S' i).M n → (S' j).M n → (S' (i + j)).M n}
variable {A B : Sys.{1} R}
namespace CrystallineSemistableComparison.GlueBL
theorem _root_.solution (φ : Sys.Hom A B (RingHom.id R)) (a u t : R) (N : ℕ) (ht : t = a * u)
    (Fil : ∀ n, ℕ → Submodule R (A.M n)) (hsm : ∀ n r, ∀ x ∈ Fil n r, a • x ∈ Fil n (r + 1))
    (hinj : ∀ n x, φ.f n x = 0 → a ^ N • x = 0) (hs : ∀ n y, ∃ x ∈ Fil n N, φ.f n x = a ^ N • y)
    (y : B.lim) : ∃ x : A.lim, (∀ n, x.1 n ∈ Fil n (2 * N)) ∧ φ.lim x = t ^ (2 * N) • y := by
  choose xs hxs hβ using fun n => hs n (y.1 n)
  have hpow : ∀ n (k r : ℕ), ∀ x ∈ Fil n r, a ^ k • x ∈ Fil n (r + k) := by
    intro n k
    induction k with
    | zero => intro r x hx; simpa using hx
    | succ k ih =>
      intro r x hx
      rw [pow_succ', mul_smul, ← add_assoc]
      exact hsm n _ _ (ih r x hx)
  have hc : ∀ n, A.r n (a ^ N • xs (n + 1)) = a ^ N • xs n := by
    intro n
    have h0 : φ.f n (A.r n (xs (n + 1)) - xs n) = 0 := by
      rw [map_sub, ← φ.comm, hβ, hβ, map_smul, y.2 n]
      exact sub_self _
    have h1 := hinj n _ h0
    rw [smul_sub, sub_eq_zero] at h1
    rw [map_smul]
    exact h1
  refine ⟨⟨fun n => u ^ (2 * N) • a ^ N • xs n, fun n => by rw [map_smul, hc]⟩, fun n => ?_, ?_⟩
  · refine Submodule.smul_mem _ _ ?_
    have := hpow n N N (xs n) (hxs n)
    rwa [← two_mul] at this
  · refine Subtype.ext (funext fun n => ?_)
    change φ.f n (u ^ (2 * N) • a ^ N • xs n) = t ^ (2 * N) • y.1 n
    rw [map_smul, map_smul, hβ, smul_smul, smul_smul]
    congr 1
    rw [ht]
    ring
end CrystallineSemistableComparison.GlueBL
