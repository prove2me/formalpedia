-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.inert_iff_mem_zpowers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:13:30.276774+00:00
-- url     : https://prove2.me/submissions/4411ccf4-e262-4757-8722-164eeb354656

import Mathlib
import Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Theorems.hex_33.hex_e5.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_span_ne_bot
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
namespace Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
theorem _root_.solution (D : D7) (p : ℕ) (hp : p.Prime)
    (hram : (span {(p : ℤ)}).ramificationIdxIn (𝓞 D.host.E) = 1)
    (𝔭 : Ideal (𝓞 D.host.F)) (h𝔭 : 𝔭.IsPrime) (hlies : 𝔭.LiesOver (span {(p : ℤ)})) :
    Inert D 𝔭 ↔ D.R.cc ∈ Subgroup.zpowers (frob D p) := by
  haveI hpf : Fact p.Prime := ⟨hp⟩
  have hgal : ∀ σ, D.host.galE σ = D.host.gal σ := fun σ => rfl
  have hbot : 𝔭 ≠ ⊥ := by
    rintro rfl
    apply span_ne_bot hp
    rw [hlies.over]
    exact Ideal.comap_bot_of_injective _ (RingHom.injective_int _)
  have heta := D.host.der.eta.1 𝔭 h𝔭 hbot
  have hInert : Inert D 𝔭 ↔ (primesOver 𝔭 (𝓞 D.host.E)).ncard ≠ 2 := by
    unfold Inert
    rcases heta with h2 | ⟨h1, hf⟩
    · rw [h2]
      simp
    · rw [h1]
      simp [hf]
  have hne : (primesOver 𝔭 (𝓞 D.host.E)).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rcases heta with h2 | ⟨h1, _⟩
    · rw [h2]; norm_num
    · rw [h1]; norm_num
  obtain ⟨P, hP⟩ := hne
  obtain ⟨hPp, hPl⟩ := hP
  haveI := hPp
  haveI := hPl
  haveI := h𝔭
  haveI := hlies
  haveI hPq : P.LiesOver (span {(p : ℤ)}) := Ideal.LiesOver.trans P 𝔭 (span {(p : ℤ)})
  have hcomap : P.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = 𝔭 := hPl.over.symm
  have hcc1 : D.R.cc ≠ 1 := by
    intro h
    have h' := congrArg (fun g : D.R.GG => g.1.1) h
    change (-1 : ℤˣ) = 1 at h'
    exact absurd h' (by decide)
  by_cases hN : p ∣ D.host.condN
  · have hsplit := D.host.der.eta.2.2 p hN P
    rw [hcomap] at hsplit
    rw [hInert]
    have hc : (primesOver 𝔭 (𝓞 D.host.E)).ncard = 2 := by
      unfold Formalism.HC.HostRaw.etaF at hsplit
      split_ifs at hsplit with hc
      exact hc
    constructor
    · intro h
      exact absurd hc h
    · intro hmem
      exfalso
      unfold frob at hmem
      split_ifs at hmem with hex
      · obtain ⟨hP', hl', hfr⟩ := hex.choose_spec.choose_spec
        haveI := hP'
        haveI := hl'
        obtain ⟨u, hu, hgu⟩ := (D.host.der.frob_any p _ _).1 hfr
        have hst : hex.choose ∈ MulAction.stabilizer _ hex.choose_spec.choose :=
          (D.host.der.decomp p _ _).2 ⟨u, 1, by simpa using hu, hgu⟩
        apply D.host.der.decompConj p hp hN hex.choose_spec.choose
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
        have hconj : D.host.conj = hex.choose ^ k := by
          unfold Formalism.HC.HostRaw.conj
          rw [← hk, hgal, ← map_zpow, MulEquiv.symm_apply_apply]
        rw [hconj]
        exact Subgroup.zpow_mem _ hst k
      · rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hmem
        exact hcc1 hmem
  · obtain ⟨σ, hσ⟩ := (D.host.der.frob p hN P).1
    have hcop : Nat.Coprime p D.host.condN := (Nat.Prime.coprime_iff_not_dvd hp).2 hN
    have hu : ((ZMod.unitOfCoprime p hcop : (ZMod D.host.condN)ˣ) : ZMod D.host.condN) = (p : ZMod _) :=
      ZMod.coe_unitOfCoprime p hcop
    have hgs : D.host.gal σ = D.host.art (ZMod.unitOfCoprime p hcop) :=
      ((D.host.der.frob p hN P).2.1 σ _ hu).1 hσ
    have hfrob : frob D p = D.host.gal σ := by
      unfold frob
      split_ifs with hex
      · obtain ⟨hP', hl', hfr⟩ := hex.choose_spec.choose_spec
        haveI := hP'
        haveI := hl'
        rw [hgal, hgs]
        exact ((D.host.der.frob p hN _).2.1 _ _ hu).1 hfr
      · exact absurd ⟨σ, P, hPp, hPq, hσ⟩ hex
    rw [hInert, hfrob, ← D.host.der.eta.2.1 p hN P σ hσ, hcomap]
    unfold Formalism.HC.HostRaw.etaF
    split_ifs with hc
    · simp [hc]
    · simp [hc]
end Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
