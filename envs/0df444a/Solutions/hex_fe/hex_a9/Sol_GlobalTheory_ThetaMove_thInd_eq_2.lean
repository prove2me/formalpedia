-- Prove2me | solution 2 for GlobalTheory.ThetaMove.thInd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:45:23.043804+00:00
-- url     : https://prove2.me/submissions/792b118b-7092-4320-99fb-b1b62d0db1a8

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_75.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerOComponents
import Definitions.hex_dc.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmulMemLocPPerO
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSdLatTwOExpS
import Definitions.hex_e6.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNatMulIntegral
import Definitions.hex_96.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqProdLocP
import Definitions.hex_f4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CrdSurjective
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexLocPNeZero
import Definitions.hex_e0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsTransvSurjInv
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiIndEqInter
import Definitions.hex_f4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SignedLiftWEq
import Definitions.hex_05.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatSumReindexOfLeSup
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitOfConjPNe
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_8c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnderEqIffMapLe
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelNotMemRowSG
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_b8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemMulLatIff
import Theorems.hex_62.hex_80.Thm_GlobalTheory_ThetaMove_Dom_le_sup
import Theorems.hex_95.hex_cb.Thm_GlobalTheory_ThetaMove_dom_tw
import Theorems.hex_2c.hex_7c.Thm_GlobalTheory_ThetaMove_negS_bound
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_ThetaMove_tw_dom
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_ThetaMove_dom_per
import Theorems.hex_e2.hex_7c.Thm_GlobalTheory_ThetaMove_full_per
import Theorems.hex_72.hex_89.Thm_GlobalTheory_ThetaMove_perO_fg
import Theorems.hex_a0.hex_23.Thm_GlobalTheory_ThetaMove_idx_ne
import Theorems.hex_1f.hex_38.Thm_GlobalTheory_ThetaMove_e_eq
import Theorems.hex_29.hex_42.Thm_GlobalTheory_ThetaMove_xiInd_mul
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_db.hex_ea.Thm_GlobalTheory_ThetaInter_finite_quot
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_ThetaMove_Dom_refl
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_a8.hex_87.Thm_GlobalTheory_ThetaMove_LiftTranslate_signed_liftW_eq
import Theorems.hex_c5.hex_2d.Thm_GlobalTheory_ThetaMove_PeriodTwist_twO_perO
import Theorems.hex_ab.hex_a6.Thm_GlobalTheory_ThetaMove_TwistSd_isSdLat_twO_expS
import Theorems.hex_16.hex_5b.Thm_GlobalTheory_ThetaMove_VolumePos_perO_fg
import Theorems.hex_b7.hex_01.Thm_GlobalTheory_ThetaMove_VolumePos_volC_pos
import Theorems.hex_7e.hex_fe.Thm_GlobalTheory_ThetaMove_embH_injective
import Theorems.hex_28.hex_ee.Thm_GlobalTheory_ThetaMove_expS_bound
import Theorems.hex_d4.hex_c7.Thm_GlobalTheory_ThetaMove_isHerm_HV
import Theorems.hex_b7.hex_1e.Thm_GlobalTheory_XiIndZero_xiInd_eq_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.ThetaMove
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
variable {X : Fields} {A : Amb X} {a b : ℕ} {S : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace GlobalTheory.ThetaMove
theorem _root_.solution (hA : Moves A a b) (hS : ∀ P ∈ S, conjPrime₂ P ∉ S) (hU : A.AAUnit S)
    {N G : Submodule (𝓞 X.E) (Sp X.E a)} {N' G' : Submodule (𝓞 X.E) (Sp X.E b)} (h : IsSdLat N) (h' : IsSdLat N') (g : IsSdLat G)
    (g' : IsSdLat G') {c : ℕ} (hc : 0 < c) (hD : Dom S (perO A.AA G G') (perO A.AA N (twist₂ N' c (expS S)))) {x t : HomE X.E a b}
    (ht : t ∈ perO A.AA G G') (htx : t - x ∈ mulLat c (homAt S N N')) (z : VCx X.Tau a b) :
    (A.chiF a b N N')⁻¹ * A.thInd S N N' c x z =
      ((Real.sqrt ((perO A.AA N (twist₂ N' c (expS S))).toAddSubgroup.relIndex (perO A.AA N N').toAddSubgroup : ℕ) : ℝ) : ℂ)⁻¹ *
        (alV A.d A.sc (embH (X.embC A.σ₀) A.δ t) *
          opU (Formalism.L2.Ker.HV A.sc) (-(embH (X.embC A.σ₀) A.δ t)) (vac A N (twist₂ N' c (expS S))) z) := by
  obtain ⟨hδ, hτ, hfg, hne, hv, hm, -⟩ := id hA
  obtain ⟨tw, tw'⟩ := GlobalTheory.ThetaMove.TwistSd.isSdLat_twO_expS X.E b N' c S hS h' hc
  have inj := embH_injective (a := a) (b := b) (X.embC A.σ₀) hδ
  have hB : BC (X.embC A.σ₀) A.δ A.AA S N N' c = lam A N (twist₂ N' c (expS S)) := by
    unfold BC halfBO
    rw [GlobalTheory.ThetaMove.PeriodTwist.twO_perO X.E a b A.AA N N' c _ h.1.fg hc (expS_bound S)]
    rfl
  have hAC : AC (X.embC A.σ₀) A.δ A.AA S N N' c = lam A N (twist₂ N' c fun Q => -expS S Q) := by
    unfold AC halfAO
    rw [GlobalTheory.ThetaMove.PeriodTwist.twO_perO X.E a b A.AA N N' c _ h.1.fg hc negS_bound]
    rfl
  have d1 : Dom S (perO A.AA N (twist₂ N' c fun Q => -expS S Q)) (perO A.AA N N') := dom_per h h (Dom.refl _ _) (tw_dom _ hc)
  have d2 : Dom S (perO A.AA N N') (perO A.AA N (twist₂ N' c (expS S))) := dom_per h h (Dom.refl _ _) (dom_tw _ hc)
  have hvol := GlobalTheory.ThetaMove.VolumePos.volC_pos X.E a b A.AA S N N' h.1.fg h'.1.fg h.1.span_eq_top h'.1.span_eq_top hfg hne
  have i1 : relIdx (lam A N (twist₂ N' c (expS S))) (lam A N N') =
      (perO A.AA N (twist₂ N' c (expS S))).toAddSubgroup.relIndex (perO A.AA N N').toAddSubgroup :=
    AddSubgroup.relIndex_map_map_of_injective _ _ inj
  have i2 : relIdx (lam A N N') (lam A N (twist₂ N' c (expS S))) ≠ 0 := by
    have f1 : (lam A N (twist₂ N' c (expS S))).FG := by
      have f2 : Module.Finite (𝓞 X.E) (perO A.AA N (twist₂ N' c (expS S))) := Module.Finite.iff_fg.2 (perO_fg h tw hfg)
      have f3 : Module.Finite ℤ (perO A.AA N (twist₂ N' c (expS S))) := Module.Finite.trans (𝓞 X.E) _
      have f4 : (perO A.AA N (twist₂ N' c (expS S))).toAddSubgroup.FG :=
        (AddGroup.fg_iff_addSubgroup_fg _).1 (Module.Finite.iff_addGroup_fg.1 f3)
      obtain ⟨T, hT⟩ := f4
      classical
      exact ⟨T.image (embH (X.embC A.σ₀) A.δ), by rw [Finset.coe_image, ← AddMonoidHom.map_closure, hT]; rfl⟩
    have := GlobalTheory.ThetaInter.finite_quot (A₁ := lam A N N') f1 (by
      rintro _ ⟨y, -, rfl⟩
      obtain ⟨n, hn, hy⟩ := full_per h h' hne y
      exact ⟨n, hn, _, hy, by rw [Nat.cast_smul_eq_nsmul, map_nsmul]⟩)
    exact AddSubgroup.index_ne_zero_of_finite
  have hsup : lam A N N' ≤ (lam A N N' ⊓ lam A N (twist₂ N' c fun Q => -expS S Q)) ⊔ (lam A N N' ⊓ lam A N (twist₂ N' c (expS S))) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (d1.le_sup d2 (full_per h tw' hne) (full_per h h' hne) (full_per h tw hne) hy)
    rw [map_add]
    exact AddSubgroup.add_mem_sup ⟨⟨_, hu.1, rfl⟩, _, hu.2, rfl⟩ ⟨⟨_, hw.1, rfl⟩, _, hw.2, rfl⟩
  have key := GlobalTheory.XiIndZero.xiInd_eq_inter _ (Formalism.L2.Ker.HV A.sc) (alV A.d A.sc) _ _ _ _ (vac A N N') (embH (X.embC A.σ₀) A.δ (A.liftW S N N' c x)) z
    (isHerm_HV _) (hv N _ h tw).2.2.1 (hv N _ h tw).2.2.2 (hv N N' h h').2.2.1 (hv N N' h h').2.1.2 hvol hsup
    (i1 ▸ idx_ne hU hne h h h' tw d2) i2
  rw [← GlobalTheory.ThetaMove.LiftTranslate.signed_liftW_eq X A a b S N G N' G' c x t _ hA hS hU h h' g g' hc hD ht htx (hv N _ h tw).2.1.2 z, hm N N' _ h h' tw, ← i1]
  refine Eq.trans ?_ key
  unfold Amb.thInd
  rw [hB, hAC, e_eq hA h h', xiInd_mul, mul_left_comm, inv_mul_cancel_left₀ (hv N N' h h').1]
end GlobalTheory.ThetaMove
