-- Prove2me | solution 1 for PositivityTheory.KReal.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:17.229402+00:00
-- url     : https://prove2.me/submissions/c8adfb17-7f05-4b1a-9e6a-09e606a62437

import Definitions.hex_03.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSplit
import Definitions.hex_7d.hex_a1.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreGen
import Theorems.hex_02.hex_62.Thm_PositivityTheory_KReal_gen_oneDeg
import Theorems.hex_98.hex_66.Thm_PositivityTheory_KReal_jHarm_polChi_homog
import Theorems.hex_f9.hex_95.Thm_FockRL_sameBlock_symm
import Theorems.hex_be.hex_69.Thm_FockRaiseLowInner_fockInner_add_right
import Theorems.hex_ca.hex_39.Thm_FockRaiseLowInner_fockInner_smul_right
import Theorems.hex_e7.hex_fc.Thm_FockRaiseLowInner_fockInner_zero_right
import Theorems.hex_cf.hex_43.Thm_PI_FHS_exists_orth
import Theorems.hex_63.hex_f9.Thm_PI_FHS_fockInner_add_right
import Theorems.hex_b1.hex_0b.Thm_PI_FHS_fockInner_self_eq_zero
import Theorems.hex_85.hex_a2.Thm_PI_FHS_fockInner_smul_right
import Theorems.hex_2e.hex_81.Thm_PI_FHS_fockInner_zero_right
import Theorems.hex_8c.hex_c7.Thm_PI_FHS_sameBlock_symm
import Theorems.hex_7c.hex_8f.Thm_PI_FockOneDegW_exists_orth
import Theorems.hex_90.hex_e0.Thm_PositivityTheory_KReal_adj2
import Theorems.hex_41.hex_f5.Thm_PositivityTheory_KReal_hwExist2
import Theorems.hex_39.hex_5c.Thm_PositivityTheory_KReal_hwK_of_hwSub
import Theorems.hex_72.hex_32.Thm_PositivityTheory_KReal_jHarmonic_stable_second_action
import Theorems.hex_36.hex_06.Thm_PositivityTheory_KReal_mem_polChi_iff_hw
import Theorems.hex_53.hex_88.Thm_PositivityTheory_KReal_polChi_stable_second_action
import Theorems.hex_4b.hex_91.Thm_fock_joint_multiplicity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution (c : ℂ) (c0 : ℚ) (hc : c = c0) (La : Ix r s → ℚ)
    (hJ : JointShape p q r s (fun _ => c0) La) (hU : ∀ ν, JointShape p q r s (fun _ => c0) ν → ν = La) :
    ∃ (d0 : ℕ) (f : Pol p q r s), (d0 : ℚ) = degW (cPair r s) (fun _ : Ix p q => c0) ∧
      f ∈ homog (Ix p q × Ix r s) d0 ∧ HwK (units (fockAct2 p q r s)) La f ∧
      ∀ U : Submodule ℂ (Pol p q r s), f ∈ U → KSt (units (fockAct2 p q r s)) U →
        jHarm p q r s ⊓ polChi p q r s c ≤ U := by
  obtain ⟨⟨f, hf⟩, hf0, hline⟩ := finrank_eq_one_iff'.1 ((fock_joint_multiplicity p q r s _ La).1 hJ)
  have hf0' : f ≠ 0 := fun h => hf0 (Subtype.ext h)
  have hfχ : f ∈ polChi p q r s c := (mem_polChi_iff_hw c c0 hc f).2 hf.1.1
  have hfj : f ∈ jHarm p q r s := hf.2
  obtain ⟨d0, hd, hfd⟩ := gen_oneDeg c c0 hc hf0' hfj hfχ
  refine ⟨d0, f, hd, hfd, hwK_of_hwSub.1 hf.1.2, fun U hfU hUK => ?_⟩
  have hVd := jHarm_polChi_homog (p := p) (q := q) (r := r) (s := s) c c0 hc d0 hd
  set V := jHarm p q r s ⊓ polChi p q r s c with hV
  have hVK : KSt (units (fockAct2 p q r s)) V := fun a b hab x hx =>
    ⟨jHarmonic_stable_second_action a b hab x hx.1, polChi_stable_second_action c _ hx.2⟩
  let Z : Submodule ℂ (Pol p q r s) :=
    { carrier := {z | z ∈ V ∧ ∀ x ∈ U ⊓ V, fockInner x z = 0}
      zero_mem' := ⟨V.zero_mem, fun x _ => PI.FHS.fockInner_zero_right x⟩
      add_mem' := fun {a b} ha hb => ⟨V.add_mem ha.1 hb.1, fun x hx => by
        rw [PI.FHS.fockInner_add_right, ha.2 x hx, hb.2 x hx, add_zero]⟩
      smul_mem' := fun t a ha => ⟨V.smul_mem t ha.1, fun x hx => by
        rw [PI.FHS.fockInner_smul_right, ha.2 x hx, mul_zero]⟩ }
  have hZ : Z = ⊥ := by
    by_contra hne
    have : FiniteDimensional ℂ (homog (Ix p q × Ix r s) d0) :=
      Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ ℂ d0)
    have : FiniteDimensional ℂ Z :=
      Submodule.finiteDimensional_of_le (S₂ := homog (Ix p q × Ix r s) d0) fun z hz => hVd hz.1
    have hZK : KSt (units (fockAct2 p q r s)) Z := by
      intro a b hab z hz
      refine ⟨hVK a b hab z hz.1, fun x hx => ?_⟩
      have hba := PI.FHS.sameBlock_symm hab
      have h1 : fockInner (fockAct2 p q r s (Eab b a) x) z =
          epsB b a * fockInner x (fockAct2 p q r s (Eab a b) z) := adj2 p q r s b a x z
      have h2 := hz.2 _ (show units (fockAct2 p q r s) b a x ∈ U ⊓ V from
        ⟨hUK b a hba x hx.1, hVK b a hba x hx.2⟩)
      rw [epsB, if_pos hba, one_mul] at h1
      exact h1.symm.trans h2
    obtain ⟨ν, g, hgZ, hg0, hgw⟩ := hwExist2 Z hne hZK
    have hg1 := (mem_polChi_iff_hw c c0 hc g).1 hgZ.1.2
    have hsh : JointShape p q r s (fun _ => c0) ν := by
      by_contra hn
      have h := (fock_joint_multiplicity p q r s _ ν).2 hn
      have : g ∈ (⊥ : Submodule ℂ (Pol p q r s)) := h ▸ ⟨⟨hg1, hgw⟩, hgZ.1.1⟩
      exact hg0 ((Submodule.mem_bot ℂ).1 this)
    obtain rfl := hU ν hsh
    obtain ⟨t, ht⟩ := hline ⟨g, ⟨hg1, hgw⟩, hgZ.1.1⟩
    have ht' : t • f = g := congrArg Subtype.val ht
    have hgU : g ∈ U ⊓ V := ⟨ht' ▸ U.smul_mem t hfU, hgZ.1⟩
    exact hg0 (PI.FHS.fockInner_self_eq_zero (hgZ.2 g hgU))
  intro v hv
  obtain ⟨y, hy, hperp⟩ := PI.FHS.exists_orth (U ⊓ V) d0 (inf_le_right.trans hVd) v
  have hz : v - y ∈ Z := ⟨V.sub_mem hv hy.2, hperp⟩
  rw [hZ, Submodule.mem_bot, sub_eq_zero] at hz
  exact hz ▸ hy.1
end PositivityTheory.KReal
