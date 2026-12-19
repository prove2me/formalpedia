-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.fmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T14:37:12.887657+00:00
-- url     : https://prove2.me/submissions/6b8db89d-d11b-4cbc-8119-d454868a618d

import Mathlib
import Definitions.hex_aa.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_StmtPhi
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_d4.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FmapOf
import Definitions.hex_4d.hex_9b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PerCHk
import Definitions.hex_f7.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PhiAIter
import Definitions.hex_24.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_MuNu
import Definitions.hex_24.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_MuNu
import Definitions.hex_2d.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_PullDSchMapId
import Definitions.hex_aa.hex_83.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_FcIsUnitSub
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_e8.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Pull
import Theorems.hex_77.hex_0f.Thm_CompanionTheory_KM_Cris_pullD_schMap_id
import Theorems.hex_c9.hex_14.Thm_CrystallineSemistableComparison_Pb_fac_ex
import Theorems.hex_e4.hex_a9.Thm_CrystallineSemistableComparison_Pb_lw_fin
import Theorems.hex_c9.hex_0b.Thm_CrystallineSemistableComparison_Pb_perC_hk
import Theorems.hex_18.hex_b1.Thm_CrystallineSemistableComparison_Pb_perC_hl
import Theorems.hex_cf.hex_3d.Thm_CrystallineSemistableComparison_Pb_teich
import Theorems.hex_6f.hex_cd.Thm_CrystallineSemistableComparison_Pb_w_fix
import Theorems.hex_24.hex_ba.Thm_CrystallineSemistableComparison_Pb_w_phi
import Theorems.hex_7d.hex_96.Thm_CrystallineSemistableComparison_facts
import Theorems.hex_18.hex_70.Thm_CrystallineSemistableComparison_factsC
import Theorems.hex_49.hex_cc.Thm_P2M_CrystallineSemistableComparison_Pb_perC_h_k_c54300ede74f
import Theorems.hex_74.hex_fb.Thm_P2M_CrystallineSemistableComparison_Pb_perC_h_k_e7bddc11b64c
import Definitions.hex_1f.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_MuMor
import Definitions.hex_4c.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_GenMuNu
import Definitions.hex_ca.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_FrobeniusIteratePoint
import Theorems.hex_4c.hex_02.Thm_CrystallineSemistableComparison_Pb_Mid_frobenius_iterate_point
import Theorems.hex_74.hex_cb.Thm_CrystallineSemistableComparison_IterG_gen_mu_nu
import Definitions.hex_7f.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PhiTTmul
import Definitions.hex_0d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TLTensor
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

/- Private copy of CrystallineSemistableComparison.Pb.Mid.mu_nu with its own proof. -/
noncomputable section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Mid
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
open CrystallineSemistableComparison.Pb.Mid
private theorem _root_.CrystallineSemistableComparison.Pb.Mid.mu_nu (r : Res l K) (N : ℕ) (hT : TeichmullerCongruence r N) (M : Model l K) (n j : ℕ)
    (x : B.Hc (B.schFn M.p) (okToOC l K) true n j) :
    mu r M n j hT (nu r M n j hT x) = (⇑(B.phiHc (B.schFn M.p) (okToOC l K) n j))^[N] x := by
  unfold mu nu muMor nuMor mIn mOut B.phiHc B.phiMorC phiP phiA
  exact IterG.gen_mu_nu (b := B.bs l true n) (ht := rfl) (F := B.schFn M.p) (κ := B.κb (okToOC l K) true n) (κ' := κm r n)
    ((base l).cris n) _ (B.phiPt (B.schFn M.p) (okToOC l K) n) _ _ N _ (ptIn (B.schFn M.p) n hT) _ _ _ (ptOut (B.schFn M.p) n hT) _ _
    (fun B₀ y => (frobenius_iterate_point (B.schFn M.p) (okToOC l K) n N B₀ y (l_zero y.1.1)).symm) j x
end

/- Private copy of CrystallineSemistableComparison.Pb.fmap_of with its own proof. -/
noncomputable section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
open CrystallineSemistableComparison.Pb
private theorem _root_.CrystallineSemistableComparison.Pb.fmap_of (r : Res l K) (Amp : ∀ M : Model l K, E.LineData M.X → Prop) (N : ℕ) (F : Fac r N)
    (C₀ : Type) [CommRing C₀] (c : Acris l →+* C₀) (ι : C₀ →+* (per l K).B) (φ : C₀ →+* C₀)
    (σ : K.fixingSubgroup → C₀ →+* C₀) (q : ℚ_[l] →+* C₀) (k : Wc.K₀ l r.k →+* C₀)
    (hC : (perCOf r C₀ c ι φ σ q k).Facts) (hR : (per l K).Facts)
    (hk : ∀ w, k (algebraMap (WittVector l r.k) (Wc.K₀ l r.k) w) = c (r.w w)) (hl : IsUnit (c l))
    (hφk : ∀ x, φ (k x) = k (Wc.frob₀ l r.k x)) (hσk : ∀ g x, σ g (k x) = k x)
    (hσw : ∀ g w, (per l K).σA g (r.w w) = r.w w)
    (hfin : ∀ M : Model l K, M.Sm → ∀ j, Module.Finite (WittVector l r.k) (LW r M j))
    (hid : ∀ M : Model l K, M.Sm → ∀ j (x : r.iso.D M j), r.iso.pull (𝟙 M.X) (Category.id_comp _) j x = x) :
    Nonempty (FMap Model.Sm (perCOf r C₀ c ι φ σ q k) r.iso (dat Amp) (fun {M N u hu a b} _ j =>
      (Model.pullH (M := M) (N := N) u hu true j).lim.toAddMonoidHom)) := by
  refine ⟨{ k := N
            ψ := fun {M} _ j => psiF r F c k hk hl M j
            fin := fun M hM j => by
              have := hfin M hM j
              exact (inferInstance : Module.Finite (Wc.K₀ l r.k) (Wc.K₀ l r.k ⊗[WittVector l r.k] LW r M j))
            pull_id := hid
            lin := fun {M} _ hM j a x f => psiF_lin r F c k hk hl M hM j a x f
            lin' := fun {M} _ _ j z x f => psiF_lin' r F c k hk hl M j z x f
            act := fun {M} _ hM j g x f => psiF_act r F c k hk hl σ hC.σ_c hσk M hM j g x f
            phi := fun {M} _ hM j _ b x f => psiF_phi r F c k hk hl φ hC.φ_c hφk M hM j b x f
            nat := fun {M M'} {u hu} {_ _} _ hM hM' j x f => psiF_nat r F c k hk hl M M' u hu hM hM' j x f
            fac := fun {M} _ hM j _ b => psiF_fac r F c k hk hl ι hC.ι_c hR hσw M hM j b }⟩
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (r : Res l K) [FiniteDimensional ℚ_[l] K] (Amp : ∀ M : Model l K, E.LineData M.X → Prop) :
    Nonempty (FMap Model.Sm r.perC r.iso (dat Amp) (pull' Amp)) := by
  obtain ⟨N, hT⟩ := teich r
  obtain ⟨F, -⟩ := fac_ex r hT (fun M n j x => Mid.mu_nu r N hT M n j x) (w_phi r) (fun g w => w_fix r g w)
  exact fmap_of r Amp N F _ r.perC.c r.perC.ι r.perC.φ r.perC.σ r.perC.q r.perC.k (factsC l K r).1 (facts l K)
    (perC_hk r) (perC_hl r) (perC_hφk r) (perC_hσk r) (w_fix r) (fun M hM j => lw_fin r M hM j)
    (fun M _ j x => CompanionTheory.KM.Cris.pullD_schMap_id l r.ρ M.p (Category.id_comp _) j x)
end CrystallineSemistableComparison.Pb
/- File-local marks: they keep these theorems out of the premise index written with the .olean, are not exported and change no statement or proof. -/
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] _root_.CrystallineSemistableComparison.Pb.Mid.mu_nu
  _root_.CrystallineSemistableComparison.Pb.fmap_of
  _root_.solution
