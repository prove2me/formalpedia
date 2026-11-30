-- Prove2me | solution 1 for GlobalTheory.DetInv.lieRank_add_card_and_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:17:05.791841+00:00
-- url     : https://prove2.me/submissions/867e4df2-53a1-4cd9-8e90-cb4de917d214

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrdersStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRank
import Theorems.hex_7f.hex_12.Thm_P2M_GlobalTheory_DetInv_incl_apply__7e55f836dfbd
import Theorems.hex_f9.hex_29.Thm_GlobalTheory_DetInv_incl_mem_eig
import Theorems.hex_c4.hex_51.Thm_GlobalTheory_DetInv_card_eq_lieRank
import Theorems.hex_c9.hex_f2.Thm_GlobalTheory_DetInv_span_eigPart_top
import Theorems.hex_e6.hex_c3.Thm_GlobalTheory_T_dvr_determinant_product_orders
import Theorems.hex_c7.hex_b4.Thm_GlobalTheory_T_intertwiner_maps_eigenspaces
import Theorems.hex_e6.hex_21.Thm_GlobalTheory_T_sandwich_datum_eigen_multiplicity
import Theorems.hex_df.hex_67.Thm_GlobalTheory_T_sandwich_datum_scalar_action


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (root ε).untilt p → ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ], ∀ (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N → ∀ (D : Datum ε h Λ) (τ : Λ →+* O) (a b : ℕ) (x : Fin a → Fin h → C) (w : Fin a → Fin h → C) (n : Fin b → Fin h → C), IsBasisOf C (lieSub C D τ) x → IsBasisOf C (wQuot C D τ) w → IsBasisOf C (alQuot C D τ) n → a = D.lieRank τ ∧ a + b = N ∧ ∀ i, ∃ y : eig C (actH D) τ, bC C D y = x i := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ N h hh D τ a b x w n hx hw hn
  obtain ⟨⟨hindT, htopT, hdimT⟩, ⟨hindH, htopH, hdimH⟩⟩ :=
    GlobalTheory.T.sandwich_datum_eigen_multiplicity p C v O hv ε hε Λ N h hh D
  refine ⟨card_eq_lieRank hv.hom_inj D τ x hx, ?_, ?_⟩
  · obtain ⟨u, -, -, hu, -⟩ := GlobalTheory.T.dvr_determinant_product_orders p C v O hv ε hε Λ a b h D τ w n hw hn
    have hspan := span_eigPart_top D τ hindT htopT (fun i => (u i : Fin h → C)) hu.2
      (fun i => (u i).2)
    have e := finrank_span_eq_card hu.1
    rw [hspan, hdimT τ, Fintype.card_fin] at e
    exact e.symm
  · intro i
    have hint := GlobalTheory.T.sandwich_datum_scalar_action p C v O hv ε hε Λ h D
    have hX : ∀ l, D.G.map (WittVector.fontaineTheta O p) * actH D l =
        actT D l * D.G.map (WittVector.fontaineTheta O p) := by
      intro l
      have e' := congrArg (fun M => M.map (WittVector.fontaineTheta O p)) (hint.2.2.1 l)
      simp only [Matrix.map_mul] at e'
      unfold actH actT
      rw [e']
      simp only [rhoTA, Matrix.map_map]
      rfl
    have hmap := (GlobalTheory.T.intertwiner_maps_eigenspaces C O Λ h (actH D) (actT D)
      (D.G.map (WittVector.fontaineTheta O p)) hX).2 htopH hindT τ
    have hbC : bC C D = Matrix.toLin' ((D.G.map (WittVector.fontaineTheta O p)).map (algebraMap O C)) :=
      rfl
    have hxi : x i ∈ lieSub C D τ := hx.2 ▸ Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨l, ⟨hlL, hlT⟩, hl⟩ := Submodule.mem_map.1 hxi
    obtain ⟨m, rfl⟩ := hlL
    have hT : incl C h (D.bb m) ∈ eig C (actT D) τ := by
      refine incl_mem_eig _ _ _ fun c => ?_
      have := (Submodule.mem_iInf _).1 hlT c
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at this
      exact this
    have hR : incl C h (D.bb m) ∈ LinearMap.range (bC C D) := by
      refine ⟨incl C h m, ?_⟩
      funext k
      rw [hbC, Matrix.toLin'_apply, incl_apply', incl_apply']
      show _ = algebraMap O C ((D.G.map (WittVector.fontaineTheta O p) *ᵥ m) k)
      rw [RingHom.map_mulVec]
      rfl
    rw [hbC] at hR
    have hmem := hmap ▸ (Submodule.mem_inf.2 ⟨hR, hT⟩)
    obtain ⟨y, hy, hyeq⟩ := Submodule.mem_map.1 hmem
    exact ⟨⟨y, hy⟩, by rw [hbC]; exact hyeq.trans hl⟩
end GlobalTheory.DetInv
