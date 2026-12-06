-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PerConj.jM_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:48:15.743543+00:00
-- url     : https://prove2.me/submissions/3e6d6723-6c14-40e3-a812-4b5dd5a8c9a2

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Theorems.hex_23.hex_a1.Thm_GlobalTheory_Mem_Col2_PerConj_cev_injective
import Theorems.hex_9b.hex_6d.Thm_GlobalTheory_Mem_Col2_PerConj_exists_cev
import Theorems.hex_3a.hex_ee.Thm_GlobalTheory_Mem_Col2_PerConj_cev_law
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PerConj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
open scoped ComplexOrder
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {R : Ranks}
  {I : ChainIn E K ι R} (Q : PerIn I) (emb : ι → E →+* K) (σ : K →+* ℂ)
variable {Q}
variable (hE : ∀ τ x, embAt σ emb τ (star x) = starRingEnd ℂ (embAt σ emb τ x))
include hE
namespace GlobalTheory.Mem.Col2.PerConj
theorem _root_.solution (h : Q.Ok) (z : Q.S'.Cl → Fr emb σ (R.N R.m - 1) → ℂ) (hz : z ∈ Q.S'.Fi emb σ Q.sgT) :
    ∃ F, jM Q emb σ F = z := by
  choose P hP hPz using fun c => exists_cev emb σ Q.sgT (hz c).1
  have hfix : ∀ b q (g : Q.S'.G b), g • Q.S'.rp b q = Q.S'.rp b q → law Q emb σ b g (P ⟨b, q⟩) = P ⟨b, q⟩ := by
    intro b q g hg
    apply cev_injective emb σ Q.sgT
    rw [cev_law emb σ hE h, hPz]
    exact (hz ⟨b, q⟩).2 ⟨g, hg⟩
  have key : ∀ b q (g : Q.S'.G b) (d : Q.S'.D b), g • Q.S'.rp b q = d →
      law Q emb σ b (Q.S'.mv b d) (P (Q.S'.cl b d)) = law Q emb σ b g (P ⟨b, q⟩) := by
    intro b q g d hd
    have hq : q = Quotient.mk (MulAction.orbitRel (Q.S'.G b) (Q.S'.D b)) d := by
      rw [← Q.S'.rp_spec b q]
      exact (Quotient.sound (⟨g, hd⟩ : (MulAction.orbitRel (Q.S'.G b) (Q.S'.D b)).r d (Q.S'.rp b q))).symm
    subst hq
    have h1 : Q.S'.mv b d • Q.S'.rp b (Quotient.mk _ d) = d := Q.S'.mv_smul b d
    have h2 := hfix b (Quotient.mk _ d) (g⁻¹ * Q.S'.mv b d) (by rw [mul_smul, h1, inv_smul_eq_iff, hd])
    refine Eq.trans ?_ (congrArg (law Q emb σ b g) h2)
    rw [← Module.End.mul_apply ((law Q emb σ b) g), ← map_mul, mul_inv_cancel_left]
  refine ⟨⟨fun b d => law Q emb σ b (Q.S'.mv b d) (P (Q.S'.cl b d)), fun b d => ⟨?_, fun g _ => ?_⟩⟩, ?_⟩
  · exact Submodule.smul_mem _ _ (polyAction_mem_VV _ _ (hP _))
  · have h1 : Q.S'.mv b d • Q.S'.rp b (Quotient.mk _ d) = d := Q.S'.mv_smul b d
    refine (key b (Quotient.mk _ d) (g * Q.S'.mv b d) (g • d) (by rw [mul_smul, h1])).trans ?_
    rw [map_mul]
    rfl
  · funext c
    have h1 := key c.1 c.2 1 (Q.S'.rep c) (one_smul _ _)
    rw [map_one] at h1
    exact (congrArg (cev emb σ Q.sgT) h1).trans (hPz c)
end GlobalTheory.Mem.Col2.PerConj
