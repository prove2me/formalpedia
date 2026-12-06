-- Prove2me | solution 2 for PositivityTheory.Rg.DzCount.B.TorusConjugationFixed.apply_mem_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:24:12.364487+00:00
-- url     : https://prove2.me/submissions/da47169d-2ab9-4b16-b147-d71d54260a98

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCommensuratedKO
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_2e.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ConjTorusSubApply
import Theorems.hex_d5.hex_87.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_torusElt_const
import Theorems.hex_04.hex_b1.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_torus_mem_twKer
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cb.hex_68.Thm_GlobalTheory_DepthZeroJac_apply_mem_twKer_of_normalizer
import Theorems.hex_c7.hex_a3.Thm_GlobalTheory_DepthZeroJac_mem_normalizer_KOne
import Theorems.hex_27.hex_e6.Thm_GlobalTheory_LocGL_exists_uniformizer
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0a.hex_2a.Thm_GlobalTheory_Published_JacquetShalikaLocalBound_exists_uniformizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount PositivityTheory.Rg.DzCount.B
open PositivityTheory.Rg.DzCount.B.TorusConjugationFixed
open GlobalTheory.IwahoriInj GlobalTheory.DepthZeroJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace PositivityTheory.Rg.DzCount.B.TorusConjugationFixed
theorem _root_.solution {τ : Representation ℂ (GL (Fin n) 𝓀[k]) W} (hτ : FinCusp τ)
    {π : Representation ℂ (GL (Fin n) k) V} {ω : kˣ →* ℂˣ} (hω : HasCentralChar π ω) {j : W →ₗ[ℂ] V}
    (hj : IsTypeMap τ π j) (g : GL (Fin n) k) (w : W) :
    π g (j w) ∈ LinearMap.range j ⊔ twKer π (KOne k (Fin n)) 1 := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer k
  obtain ⟨⟨a, _ha⟩, hg⟩ := GlobalTheory.UnramDoublingProof.exists_cell hϖ g
  obtain ⟨k1, h1, k2, h2, hg'⟩ := DoubleCoset.mem_doubleCoset.1 hg
  rw [hg', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← hj.2 ⟨k2, h2⟩]
  set w' := τ (redK k (Fin n) ⟨k2, h2⟩) w
  have hmid : π (GlobalTheory.GLDoubling.torusElt k (Fin n) ϖ a) (j w') ∈
      LinearMap.range j ⊔ twKer π (KOne k (Fin n)) 1 := by
    by_cases ha : ∃ i l, a i ≠ a l
    · exact Submodule.mem_sup_right (torus_mem_twKer hτ hj hϖ a ha w')
    · push_neg at ha
      obtain ⟨c, hc⟩ : ∃ c, a = fun _ => c := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; exact ⟨0, funext fun i => i.elim0⟩
        · exact ⟨a ⟨0, hn⟩, funext fun i => ha i _⟩
      rw [hc, torusElt_const, hω]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ _ ⟨w', rfl⟩)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hmid
  rw [← hyz, map_add]
  obtain ⟨w'', rfl⟩ := hy
  refine add_mem (Submodule.mem_sup_left ⟨_, hj.2 ⟨k1, h1⟩ w''⟩) (Submodule.mem_sup_right ?_)
  exact apply_mem_twKer_of_normalizer (mem_normalizer_KOne h1) hz
end PositivityTheory.Rg.DzCount.B.TorusConjugationFixed
