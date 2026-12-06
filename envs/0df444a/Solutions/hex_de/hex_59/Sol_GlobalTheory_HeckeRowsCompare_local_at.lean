-- Prove2me | solution 1 for GlobalTheory.HeckeRowsCompare.local_at
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:51.987625+00:00
-- url     : https://prove2.me/submissions/461ad323-27bd-46aa-aa0e-90cfd4410631

import Mathlib
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertLocalIndices
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
import Theorems.hex_77.hex_63.Thm_GlobalTheory_HeckeRowsCompare_exists_unif
import Theorems.hex_31.hex_63.Thm_GlobalTheory_HeckeRowsCompare_fin_inj
import Theorems.hex_1b.hex_ab.Thm_GlobalTheory_HeckeRowsCompare_fin_lift
import Theorems.hex_43.hex_61.Thm_GlobalTheory_HeckeRowsCompare_isDC_image
import Theorems.hex_83.hex_3a.Thm_GlobalTheory_HeckeRowsCompare_isPrimeIdem_of_inert
import Theorems.hex_ac.hex_00.Thm_GlobalTheory_HeckeRowsCompare_suppF_iff
import Theorems.hex_6d.hex_5b.Thm_GlobalTheory_IdemSupport_commute_of_suppF
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_2e.hex_ad.Thm_GlobalTheory_IdemSupport_exists_placeIdem
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_72.hex_15.Thm_GlobalTheory_IdemSupport_under_cP
import Theorems.hex_34.hex_f2.Thm_GlobalTheory_InertDoubleCoset_inert_double_cosets
import Theorems.hex_d7.hex_70.Thm_GlobalTheory_InertDoubleCoset_one_mem_KsphC
import Theorems.hex_b6.hex_26.Thm_GlobalTheory_LevSplit_lev_split
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
namespace GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Inert
variable {v : HeightOneSpectrum (𝓞 D.host.F)} {P : Pl D.host.E}
end Inert
end GlobalTheory.HeckeRowsCompare
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
namespace GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Inert
variable {v : HeightOneSpectrum (𝓞 D.host.F)} {P : Pl D.host.E}
end Inert
end GlobalTheory.HeckeRowsCompare
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
namespace GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Local
variable (V : HSp D)
set_option maxHeartbeats 1000000
theorem local_data (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (L : LevDat D.host.E ℂ V.rank) (hβ : IsBaseFrame V β Λ 1) {v : HeightOneSpectrum (𝓞 D.host.F)} {P : Pl D.host.E}
    (h : IndefiniteRowSideFullHecke.InertLocalIndices.InertOver v P) (hg : P ∉ L.Pg) (hq : P ∉ L.Q) :
    GlobalTheory.HkB.LocSplit (levEnv V β L).J (locGrp V v) ∧
      (∀ k : (levEnv V β L).J, (k : Bridge.Gf V) ∈ locGrp V v → (levEnv V β L).χ k = 1) ∧
      ∀ x ∈ locGrp V v, ∃ B : Finset (Bridge.Gf V), Bridge.IsDC (levEnv V β L).J x B ∧ ∀ b ∈ B, b ∈ locGrp V v := by
  classical
  refine (GlobalTheory.IdemSupport.exists_placeIdem (D := D) v).elim fun ε hε => ?_
  have hP := isPrimeIdem_of_inert h hε
  have h01 := (GlobalTheory.IdemSupport.supported_group_and_prime_idempotents V).2.2.1 P _ _ hP
  have hoff : ∀ PP, PP ∈ (flag1L L).Pg ∨ PP ∈ (flag1L L).Q → PP ≠ P ∧ ¬ IsConjPl PP P := fun PP hPP => by
    have h1 : PP ≠ P := fun e => by
      subst e
      exact hPP.elim hg hq
    refine ⟨h1, fun hc => h1 (eq_of_under h ?_)⟩
    rw [← GlobalTheory.IdemSupport.under_cP, ← (GlobalTheory.IdemSupport.isConjPl_iff PP P).1 hc]
    exact under_eq h
  have h1 : ((1 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := by
    rw [Nat.cast_one]
    exact (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top
  have h03 := (GlobalTheory.LevSplit.lev_split V β Λ 1 (flag1L L) hβ).2 P _ _ hP h1 hoff
  have hK := h03.1
  have hχ := h03.2.1
  have hsp := h03.2.2
  have hJ : ∀ g ∈ GfC V, fin V g ∈ (levEnv V β L).J ↔ g ∈ levG V β (flag1L L) := fun g hg => ⟨fun h => ⟨hg, h⟩, fun h => h.2⟩
  have hlift : ∀ x ∈ locGrp V v, ∃ g, SuppF V (algebraMap _ _ ε) g ∧ fin V g = x := fun x hx => by
    obtain ⟨g, hg, rfl⟩ := fin_lift V x
    exact ⟨g, (suppF_iff V hε hg).2 hx, rfl⟩
  have hloc : ∀ g, SuppF V (algebraMap _ _ ε) g → fin V g ∈ locGrp V v := fun g hg => (suppF_iff V hε (h01.2.2.1 g hg)).1 hg
  have hs : GlobalTheory.HkB.LocSplit (levEnv V β L).J (locGrp V v) := by
    intro k hk
    obtain ⟨g, hg, rfl⟩ := fin_lift V k
    obtain ⟨k₁, h₁, k₂, h₂, s₁, s₂, rfl⟩ := hsp g ((hJ g hg).1 hk)
    refine ⟨fin V k₁, (hJ _ h₁.1).2 h₁, fin V k₂, (hJ _ h₂.1).2 h₂, hloc _ s₁, map_mul _ _ _, fun l hl => ?_⟩
    obtain ⟨l', hl', rfl⟩ := hlift l hl
    exact (GlobalTheory.IdemSupport.commute_of_suppF V (by rw [mul_sub, mul_one, h01.1, sub_self]) hl' s₂).symm.map (fin V)
  refine ⟨hs, ?_, fun x hx => ?_⟩
  · rintro ⟨k, hk⟩ hl
    obtain ⟨g, hg, rfl⟩ := hlift k hl
    exact Units.ext (hχ g ((hJ g (h01.2.2.1 g hg)).1 hk) hg)
  · obtain ⟨g, hg, rfl⟩ := hlift x hx
    obtain ⟨R, hR, hc⟩ := (GlobalTheory.InertDoubleCoset.inert_double_cosets V P _ hP (exists_unif h) g hg).2.1
    refine ⟨R.image (fin V), isDC_image (fin V) (GfC V) hs {k | k ∈ KsphC V ∅ ∧ SuppF V (algebraMap _ _ ε) k} (fin_inj V) (fun k hk => h01.2.2.1 k hk.2)
      ⟨GlobalTheory.InertDoubleCoset.one_mem_KsphC V, (GlobalTheory.IdemSupport.suppGroup V _).one_mem⟩
      (fun k hk => (hJ k (h01.2.2.1 k hk.2)).2 ((hK k hk.2).2 hk.1)) (fun y hy hl => ?_) hx
      (fun γ hγ => hloc γ (hR γ hγ)) hc.1 hc.2, fun b hb => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := hlift y hl
      exact ⟨k, ⟨(hK k hk).1 ((hJ k (h01.2.2.1 k hk)).1 hy), hk⟩, rfl⟩
    · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hb
      exact hloc γ (hR γ hγ)
end Local
end GlobalTheory.HeckeRowsCompare
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem solution (hC : R.Char F) {t : T} (i : IndefiniteRowSideFullHecke.InertLocalIndices.InertIx R t) :
    GlobalTheory.HkB.LocSplit (IndefiniteRowSideFullHecke.InertLocalIndices.levX R t) (locGrp D.sp.X' i.v) ∧
      (∀ k : IndefiniteRowSideFullHecke.InertLocalIndices.levX R t, (k : Bridge.Gf D.sp.X') ∈ locGrp D.sp.X' i.v →
        (levEnv D.sp.X' R.βX (R.datXt t)).χ k = 1) ∧
      ∀ x ∈ locGrp D.sp.X' i.v, ∃ B : Finset (Bridge.Gf D.sp.X'),
        Bridge.IsDC (IndefiniteRowSideFullHecke.InertLocalIndices.levX R t) x B ∧ ∀ b ∈ B, b ∈ locGrp D.sp.X' i.v := by
  exact hC.lev.βX.elim fun _ hc =>
    local_data D.sp.X' R.βX R.ΛX (R.datXt t) (by rwa [one_pow] at hc) i.inert (fun h => i.offS (hC.fam.Sb h)) i.offQ
