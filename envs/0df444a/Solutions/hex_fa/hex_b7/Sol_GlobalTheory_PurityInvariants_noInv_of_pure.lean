-- Prove2me | solution 1 for GlobalTheory.PurityInvariants.noInv_of_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:27.5086+00:00
-- url     : https://prove2.me/submissions/580b2f1c-cea9-4a1b-a196-8904da4e3ddd

import Mathlib
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_68.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAwayOfPure
import Theorems.hex_42.hex_58.Thm_GlobalTheory_PurityInvariants_isRoot_of_eigen
import Theorems.hex_a2.hex_47.Thm_GlobalTheory_PurityInvariants_eigen_of_dual
import Theorems.hex_b8.hex_eb.Thm_GlobalTheory_PurityInvariants_one_lt_norm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_fd.hex_e8.Thm_ReciprocityTheory_Gal_cycZ_of_isFrob
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.PurityInvariants
namespace GlobalTheory.PurityInvariants
theorem _root_.solution : ∀ (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (ι : FractionRing (D.ntw.O0 i) →+* ℂ), Pure i s ι → ∀ v, v ∉ placesOver D.host.E (D.ntw.l i) → v ∉ Spl (X := D.ntw) i → NoInv i (Tmat i s) v ∧ NoInv i (Tdual i s) v := by
  intro D i s ι hP v hv hs
  have hq : (1 : ℝ) < ((normV v : ℕ) : ℝ) := one_lt_norm v
  have ht : (5 : ℝ) ≤ (D.R.t : ℝ) := by
    have := D.R.rank_add_five_le
    exact_mod_cast (by omega : 5 ≤ D.R.t)
  have hlt : ((normV v : ℕ) : ℝ) ^ ((1 - (D.R.t : ℝ)) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hl : ((D.ntw.l i : ℕ) : 𝓞 D.host.E) ∉ v.asIdeal := by
    intro h
    apply hv
    unfold placesOver
    exact h
  constructor
  · intro A hA x hx
    by_contra hx0
    obtain ⟨σ, hσ⟩ := ReciprocityTheory.Gal.exists_isFrob (F := D.host.E) hA
    have hdec : σ ∈ Dec (F := D.host.E) A := by
      unfold Formalism.ConjugateSelfDual.IsFrob at hσ
      exact hσ.1
    have e := hx σ hdec
    have hr := isRoot_of_eigen (algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i))) ι (Tmat i s σ) 1 x hx0
      (by rw [one_smul]; exact e)
    have hn := hP v hv hs A hA σ hσ _ hr
    rw [map_one, norm_one] at hn
    linarith
  · intro A hA x hx
    by_contra hx0
    obtain ⟨σ, hσ⟩ := ReciprocityTheory.Gal.exists_isFrob (F := D.host.E) hA
    have hdec : σ ∈ Dec (F := D.host.E) A := by
      unfold Formalism.ConjugateSelfDual.IsFrob at hσ
      exact hσ.1
    have e := hx σ hdec
    have hu : IsUnit (Tmat i s σ).det := by
      unfold Tmat
      rw [Matrix.det_smul]
      exact ((Units.isUnit _).pow _).mul ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _))
    have e2 := eigen_of_dual (algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i))) (Tmat i s σ) hu
      ((eps0 D.ntw i σ : (D.ntw.O0 i)ˣ) : D.ntw.O0 i) x (by unfold Tdual at e; exact e)
    have hr := isRoot_of_eigen (algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i))) ι (Tmat i s σ).transpose _ x hx0 e2
    rw [Matrix.charpoly_transpose] at hr
    have hn := hP v hv hs A hA σ hσ _ hr
    have hc : ((eps0 D.ntw i σ : (D.ntw.O0 i)ˣ) : D.ntw.O0 i) = (normV v : ℕ) := by
      unfold eps0
      rw [MonoidHom.comp_apply, Units.coe_map]
      exact (congrArg (algebraMap _ (D.ntw.O0 i)) (ReciprocityTheory.Gal.cycZ_of_isFrob hl hA hσ)).trans (map_natCast _ _)
    rw [hc, map_natCast, map_natCast, Complex.norm_natCast] at hn
    linarith
end GlobalTheory.PurityInvariants
