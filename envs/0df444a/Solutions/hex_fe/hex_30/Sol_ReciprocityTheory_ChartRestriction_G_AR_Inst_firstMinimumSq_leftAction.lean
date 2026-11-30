-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Inst.firstMinimumSq_leftAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:48.328276+00:00
-- url     : https://prove2.me/submissions/1de1c190-3f18-4024-a01e-2d4b16058141

import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_88.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfC
import Definitions.hex_61.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfA
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ae.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMajorantFlags
import Definitions.hex_80.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlagSpanBounds
import Definitions.hex_c3.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfB
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Theorems.hex_b8.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_maj_lact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst
open NumberField ReciprocityTheory.ChartRestriction.G.FD Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.AR.Inst
theorem _root_.solution (X : Data E r) {γ : GL (Fin r) E} (hγ : γ ∈ X.Γ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    X.firstMinimumSq (lact γ x) = X.firstMinimumSq x := by
  have hγi : γ⁻¹ ∈ X.Γ := X.Γ.inv_mem hγ
  have hmem : ∀ (δ : GL (Fin r) E), δ ∈ X.Γ → ∀ v, v ∈ X.Λ →
      ((δ : Matrix (Fin r) (Fin r) E) *ᵥ v) ∈ X.Λ := fun δ hδ v hv => ((X.Γ_stab δ hδ).2 v).1 hv
  have hinv1 : ∀ v : Fin r → E, ((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ
      ((γ : Matrix (Fin r) (Fin r) E) *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have hinv2 : ∀ v : Fin r → E, (γ : Matrix (Fin r) (Fin r) E) *ᵥ
      (((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have hS : {t | ∃ v ∈ X.Λ, v ≠ 0 ∧ t = ∑ τ, X.c τ * X.maj (lact γ x) τ (Data.emb τ.1 v)} =
      {t | ∃ v ∈ X.Λ, v ≠ 0 ∧ t = ∑ τ, X.c τ * X.maj x τ (Data.emb τ.1 v)} := by
    ext t
    constructor
    · rintro ⟨v, hv, hv0, rfl⟩
      refine ⟨((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ v, hmem _ hγi v hv, ?_, ?_⟩
      · intro h0
        apply hv0
        rw [← hinv2 v, h0, mulVec_zero]
      · exact Finset.sum_congr rfl fun τ _ => by rw [maj_lact X hγ hx]
    · rintro ⟨v, hv, hv0, rfl⟩
      refine ⟨(γ : Matrix (Fin r) (Fin r) E) *ᵥ v, hmem _ hγ v hv, ?_, ?_⟩
      · intro h0
        apply hv0
        rw [← hinv1 v, h0, mulVec_zero]
      · exact Finset.sum_congr rfl fun τ _ => by rw [maj_lact X hγ hx, hinv1]
  unfold Data.firstMinimumSq
  rw [hS]
end ReciprocityTheory.ChartRestriction.G.AR.Inst
