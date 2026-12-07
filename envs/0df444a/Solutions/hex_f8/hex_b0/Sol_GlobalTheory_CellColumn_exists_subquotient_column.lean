-- Prove2me | solution 1 for GlobalTheory.CellColumn.exists_subquotient_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:52.704488+00:00
-- url     : https://prove2.me/submissions/2d3b3e74-4d84-4593-b5ec-2ac12031caf8

import Mathlib
import Definitions.hex_0b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerNonzeroRestrictionStatement
import Definitions.hex_b4.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockInducedRepDecompositionStatement
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockInducedRepIntertwiningStatement
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_b7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationSigmaEquivReindex
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_69.hex_73.Thm_GlobalTheory_T_block_induced_rep_decomposition
import Theorems.hex_51.hex_09.Thm_GlobalTheory_T_block_induced_rep_intertwining
import Theorems.hex_bf.hex_e9.Thm_GlobalTheory_T_intertwiner_nonzero_restriction
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CellColumn
namespace GlobalTheory.CellColumn
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {α β : Type} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β] [DecidableEq β]
    {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
    {c : β → α → Type} [∀ j i, Fintype (c j i)] [∀ j i, DecidableEq (c j i)]
    (g : ∀ j, (Σ i, c j i) ≃ m' j) {W : Type} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (∀ j, GlobalTheory.SmGL.Levi k (c j)) W) (ψ : (∀ j, GlobalTheory.SmGL.Levi k (c j)) →* ℂˣ),
    (∀ z w, τ z w = (ψ z : ℂ) • w) → ∀ (j₀ : β) (ν : GlobalTheory.SmGL.Levi k m' →* ℂˣ)
    {W' Vy : Type} [AddCommGroup W'] [Module ℂ W'] [AddCommGroup Vy] [Module ℂ Vy]
    (Q : Representation ℂ (GL (m' j₀) k) W') (Y : Representation ℂ (GL (m' j₀) k) Vy),
    GlobalTheory.SmGL.IsSubquotient Q
      ((GlobalTheory.SmGL.twist (GlobalTheory.SmGL.relInd g τ) ν).comp (MonoidHom.mulSingle (fun j => GL (m' j) k) j₀)) →
    ∀ F : Q.IntertwiningMap Y, F ≠ 0 →
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V') (Q' : Representation ℂ (GL (m' j₀) k) V'),
      GlobalTheory.SmGL.IsSubquotient Q' (GlobalTheory.SmGL.twist (GlobalTheory.SmGL.parInd (g j₀)
        (GlobalTheory.SmGL.ofChar (ψ.comp (MonoidHom.mulSingle (fun j => GlobalTheory.SmGL.Levi k (c j)) j₀))))
        (ν.comp (MonoidHom.mulSingle (fun j => GL (m' j) k) j₀))) ∧
      ∃ F' : Q'.IntertwiningMap Y, F' ≠ 0 := by
  intro k _ _ _ _ α β _ _ _ _ _ m' _ _ c _ _ g W _ _ τ ψ hτ j₀ ν W' Vy _ _ _ _ Q Y hQ F hF
  obtain ⟨S, q, hq⟩ := hQ
  obtain ⟨w, hw⟩ : ∃ w, F w ≠ 0 := by
    by_contra h
    push_neg at h
    exact hF (Representation.IntertwiningMap.ext (LinearMap.ext h))
  obtain ⟨s, rfl⟩ := hq w
  obtain ⟨ι, _, y, l, R, hsR, hR⟩ := GlobalTheory.T.block_induced_rep_intertwining k g τ ψ hτ j₀ ν (s : _)
  choose E hE using fun i => GlobalTheory.T.block_induced_rep_decomposition k g τ ψ hτ j₀ ν (y i) (l i)
  obtain ⟨S', φ', hφ'⟩ := GlobalTheory.T.intertwiner_nonzero_restriction _ _ Y E R S (F.comp q) s hsR hw
    (fun v hv h0 => hR v hv fun i x => by rw [← hE i v x, h0 i]; rfl)
  exact ⟨_, _, _, S'.toRepresentation, ⟨S', .id _, Function.surjective_id⟩, φ', hφ'⟩
end GlobalTheory.CellColumn
