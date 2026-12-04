-- Prove2me | solution 1 for GlobalTheory.FinWeilO.IsLatRep.split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:16:29.034081+00:00
-- url     : https://prove2.me/submissions/770a5e36-08ef-4c65-bd00-d144acd2f513

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfFinite
import Definitions.hex_fa.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGoodIndexNormalizationNegativeInert
import Definitions.hex_94.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanHeisenbergTranslatesOfLatticeVacuaEqTopStatement
import Definitions.hex_1e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationOfLatticeVacuaStatement
import Definitions.hex_5a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormNormalizedHeisenbergIntertwinerStatement
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormNormalizedHeisenbergIntertwinerEqStatement
import Definitions.hex_66.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerFixesOfLocalVacuumStatement
import Definitions.hex_7c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlacesSelectingAdelicIdempotentStatement
import Definitions.hex_6e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeCharStatement
import Definitions.hex_fe.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGeneratedStatement
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevelStatement
import Definitions.hex_26.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyUnitaryPairKeepsCompletedLatticeStatement
import Definitions.hex_6f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeisenbergInvariantMeanSquareFormStatement
import Definitions.hex_06.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeNotDvdRelIndexSplitPlaceStatement
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryPairActionStatement
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Theorems.hex_c5.hex_d1.Thm_GlobalTheory_FinWeilO_gamF_rhoF
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_1d.hex_9e.Thm_GlobalTheory_FinWeilO_coe_mulF
import Theorems.hex_58.hex_74.Thm_GlobalTheory_FinWeilO_coe_opF
import Theorems.hex_86.hex_ab.Thm_GlobalTheory_FinWeilO_idx_latF_eq
import Theorems.hex_b7.hex_fa.Thm_GlobalTheory_FinWeilO_isHeis_opF
import Theorems.hex_2d.hex_ab.Thm_GlobalTheory_FinWeilO_mulF_apply
import Theorems.hex_24.hex_5b.Thm_GlobalTheory_FinWeilO_phase_half
import Theorems.hex_18.hex_63.Thm_GlobalTheory_LatNhds_actO_smul
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_6e.hex_2c.Thm_GlobalTheory_PlaceModel_idem_smul_mem
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_d1.hex_32.Thm_GlobalTheory_SplitScalar_idem_smul_mem
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_SplitScalar_isHalf_smul
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_2c.hex_cc.Thm_GlobalTheory_SplitScalar_off_smul_actO
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_f8.hex_7f.Thm_GlobalTheory_T_inertPrime_not_dvd_relIndex_splitPlace
import Theorems.hex_ad.hex_e8.Thm_GlobalTheory_T_invariantForm_normalizedHeisenbergIntertwiner_eq
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinWeilO
open GlobalTheory.SplitScalar GlobalTheory.FinWeil GlobalTheory.WeilParts
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
open GlobalTheory.FinWeilO.IsLatRep
variable {hψ : IsCharAF D.host.F ψ} {w : 𝓞 D.host.E} {lam : ℕ →* ℂ}
  {Om : GA D S × GA D T →* Module.End ℂ (thetaSub ψ S T)} (h : IsLatRep hψ ΛS ΛT w lam Om)
include h
namespace GlobalTheory.FinWeilO.IsLatRep
theorem _root_.solution
    (hsq : ∀ n : ℕ, n ≠ 0 → (∀ q : ℕ, q.Prime → Formalism.MainNotions.StandardLatticesGL3.InertQ D q → ¬ q ∣ n) → lam n = (Real.sqrt n : ℂ))
    {e : AE D} (he : IsSplitIdem D e) {g : GA D S} {k : GA D T} (hg : SuppAt e S g) (hk : SuppAt e T k) :
    ∃ r : ℝ, 0 < r ∧ ∀ ℓ : (WO S T → ℂ) →ₗ[ℂ] ℂ,
      (∀ u : WO S T, (∀ i j, cA D e * u i j = u i j) → ∀ f, IsThetaFunO ψ S T f → ℓ (heisO ψ S T u f) = ℓ f) →
      ∀ f : thetaSub ψ S T, ℓ (Om (g, k) f) = (r : ℂ) * ℓ f := by
  have he' := isSplitIdem_conj he
  have hm : ∀ (a b : AE D) (x : XF S T), mulF S T a (mulF S T b x) = (a * b) • x := fun a b x => smul_smul a b x
  have hc : ∀ (a : AE D) (x : XF S T), rhoF S T (g, k) (mulF S T a x) = mulF S T a (rhoF S T (g, k) x) :=
    fun a x => XF.ext (actO_smul _ _ _ _)
  obtain ⟨n, hn, hℓ⟩ := GlobalTheory.T.invariantForm_normalizedHeisenbergIntertwiner_eq (isHeis_opF hψ S T h.hw) lam _ h.sd h.span (rhoF S T (g, k)) (gamF_rhoF _)
    (h.sd' _) (h.fin _) (Om (g, k)) (h.op _) (h.vac _) (mulF S T e) (mulF S T (cA D e))
    (fun x => by rw [hm, he.1, mulF_apply]) (fun x => by rw [hm, he'.1, mulF_apply])
    (fun x => by rw [hm, he.2.1, zero_smul]) (fun x => by rw [hm, mul_comm, he.2.1, zero_smul])
    (fun x y => by rw [gamF, gamF, coe_mulF, coe_mulF, symplO_smul])
    (fun a ha => idem_smul_mem he.1 _ ha) (fun a ha => idem_smul_mem he'.1 _ ha) (hc e) (hc _)
    (fun x => XF.ext (by
      have := off_smul_actO hg hk (x : WO S T)
      rw [sub_smul, sub_smul, add_smul, add_smul, one_smul, one_smul, ← sub_sub, ← sub_sub] at this
      exact this))
  have hi := h.fin (g, k)
  have hl := hsq _ hi (by
    rw [idx_latF_eq] at hi ⊢
    refine GlobalTheory.T.inertPrime_not_dvd_relIndex_splitPlace D S T e he _ _ (GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _) ?_ ?_ ?_ hi
    · rintro a ha _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨a • x, GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ a ha _ hx, rfl⟩, actO_smul g k a x⟩
    · rintro _ ⟨x, -, rfl⟩
      exact x.fin
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      show (1 - (e + cA D e)) • actO S T g k x ∈ _
      rw [off_smul_actO hg hk, sub_smul, add_smul, one_smul]
      exact sub_mem hx (add_mem (idem_smul_mem he.1 _ hx) (idem_smul_mem he'.1 _ hx)))
  refine ⟨(Real.sqrt (idx (latF S T ΛS ΛT) ((latF S T ΛS ΛT).map (rhoF S T (g, k))) : ℕ))⁻¹ * n,
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hi)))) (Nat.cast_pos.2 hn),
    fun ℓ h1 f => ?_⟩
  have := hℓ (ℓ ∘ₗ (thetaSub ψ S T).subtype) (fun u m => by
    have h2 : IsHalf (cA D e) (mulF S T (cA D e) u : WO S T) := isHalf_smul he'.1 _
    show ℓ (opF hψ S T w (mulF S T (cA D e) u) m : WO S T → ℂ) = ℓ m
    rw [coe_opF, phase_half he' w h2, one_smul]
    exact h1 _ h2 _ m.2) f
  rw [hl] at this
  push_cast
  exact this
end GlobalTheory.FinWeilO.IsLatRep
