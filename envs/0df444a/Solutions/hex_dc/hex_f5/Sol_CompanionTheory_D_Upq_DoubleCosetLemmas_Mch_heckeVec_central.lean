-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.heckeVec_central
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:41:51.045136+00:00
-- url     : https://prove2.me/submissions/72f19cc6-cf8e-4425-b5dd-fa61476230fe

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_af.hex_fb.Thm_GlobalTheory_LFun_heckeVec_dosetInd
import Theorems.hex_80.hex_58.Thm_GlobalTheory_WeylGL_mem_doset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
theorem solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {J : Subgroup G}
    {ρ : Representation ℂ G V} {x : V} (hx : x ∈ fixed ρ J) {z : G} (hz : ∀ g, z * g = g * z) :
    heckeVec ρ J (dosetInd ℂ J z) x = ρ z x := by
  rw [heckeVec_dosetInd hx (R := {z}) (by
    intro γ hγ
    rw [Finset.mem_singleton.1 hγ]
    exact mem_doset.2 ⟨1, one_mem _, 1, one_mem _, by simp⟩) (by
    intro g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_doset.1 hg
    refine ⟨z, ⟨Finset.mem_singleton_self _, ?_⟩, fun γ hγ => Finset.mem_singleton.1 hγ.1⟩
    rw [← hz a, show z⁻¹ * (z * a * b) = a * b by group]
    exact mul_mem ha hb), Finset.sum_singleton]
