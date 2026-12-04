-- Prove2me | solution 1 for GlobalTheory.KerT.UK.up_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:19:12.429493+00:00
-- url     : https://prove2.me/submissions/13ad2542-17bb-411c-ab97-96661e07e296

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_d2.hex_54.Thm_GlobalTheory_KerT_UK_f_sub
import Theorems.hex_33.hex_10.Thm_GlobalTheory_KerT_UK_exists_f_one
import Theorems.hex_98.hex_4d.Thm_GlobalTheory_KerT_UK_up_ok
import Theorems.hex_0f.hex_45.Thm_GlobalTheory_KerT_UK_up_at
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_KerT_UK_inv_mem_up
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_4f.Thm_Formalism_L2_Col_Deco_Ok_up_f_inv
import Theorems.hex_01.hex_87.Thm_Formalism_L2_Col_Deco_up_congr
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.UK
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox moveScal idxExp locScal)
open GlobalTheory.CharValCompare (IsFr exists_isFr ordDet_eq intAt_iff dt dt_eq dt_ne)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
variable {P : ST} (hP : MoveHyp ST SG P) (hP' : MoveHyp ST SG' P) {q : 𝓞 E} (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2)
  {d : Deco E a ST SG} {d' : Deco E b ST SG'} (hd : d.Ok) (hd' : d'.Ok) {x : HomE E a b}
include hP' hq hq2 hd hd'
namespace GlobalTheory.KerT.UK
theorem _root_.solution {d₁ d₂ : Deco E b ST SG'} (h₁ : d'.IsUp P q d₁) (h₂ : d'.IsUp P q d₂) (r₁ : Rel d d₁ x) (r₂ : Rel d d₂ x) :
    d₁ = d₂ := by
  obtain ⟨e, he, hfe⟩ := exists_f_one hd P
  have key : ∀ x₁ ∈ d'.N, d'.f P x₁ = 1 → Rel d (d'.up P q x₁) x → x e - (algebraMap (𝓞 E) E q)⁻¹ • x₁ ∈ d'.at P.1 := by
    intro x₁ hx₁ hf₁ r
    have hu : d'.IsUp P q (d'.up P q x₁) := ⟨x₁, hx₁, hf₁, rfl⟩
    obtain ⟨m1, m2⟩ := r P e (le_locP _ _ he)
    have m3 := inv_mem_up hP' hq hq2 hd' hx₁ hf₁
    rw [up_at hP' hq hq2 hd' hu, f_sub (up_ok hP' hq hq2 hd' hu) P m1 m3, m2, hfe, hd'.up_f_inv P hP' hq hq2 hx₁ hf₁, sub_self]
    exact ⟨sub_mem m1 m3, rfl⟩
  obtain ⟨x₁, hx₁, hf₁, rfl⟩ := h₁
  obtain ⟨x₂, hx₂, hf₂, rfl⟩ := h₂
  have h3 := sub_mem (key x₂ hx₂ hf₂ r₂) (key x₁ hx₁ hf₁ r₁)
  rw [sub_sub_sub_cancel_left, ← smul_sub] at h3
  obtain ⟨s, hs, h4⟩ := (mem_locP _ _ _).1 h3
  have hq0 : algebraMap (𝓞 E) E q ≠ 0 := fun h0 => hq2 (by
    rw [(FaithfulSMul.algebraMap_eq_zero_iff (𝓞 E) E).1 h0]
    exact Ideal.zero_mem _)
  refine d'.up_congr P q (mem_smul_of_loc (sub_mem hx₁ hx₂) hs ?_)
  have e1 : s • (x₁ - x₂) = q • s • (algebraMap (𝓞 E) E q)⁻¹ • (x₁ - x₂) := by
    rw [smul_comm q s, ← algebraMap_smul E q, smul_smul (algebraMap (𝓞 E) E q), mul_inv_cancel₀ hq0, one_smul]
  rw [e1]
  exact Submodule.smul_mem_smul hq h4
end GlobalTheory.KerT.UK
