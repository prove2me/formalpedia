-- Prove2me | solution 1 for GlobalTheory.DetInv.span_eigPart_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:51:03.396433+00:00
-- url     : https://prove2.me/submissions/623d8685-5859-4ce6-8df7-06851bfae606

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrdersStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspacesStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_c0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRank
import Theorems.hex_7f.hex_12.Thm_P2M_GlobalTheory_DetInv_incl_apply__7e55f836dfbd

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {C : Type} [Field C] [Algebra O C]
  {ε : PreTilt O p} {h : ℕ} {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ]
namespace GlobalTheory.DetInv
theorem _root_.solution (D : Datum ε h Λ) (τ : Λ →+* O)
    (hind : iSupIndep (fun σ : Λ →+* O => eig C (actT D) σ))
    (htop : (⨆ σ : Λ →+* O, eig C (actT D) σ) = ⊤) {n : ℕ} (u : Fin n → Fin h → C)
    (hu : Submodule.span O (Set.range u) = eigPart C (actT D) τ ⊤) (hue : ∀ i, u i ∈ eig C (actT D) τ) :
    Submodule.span C (Set.range u) = eig C (actT D) τ := by
  set S := Submodule.span C (Set.range u) with hSdef
  set R := ⨆ σ : {σ : Λ →+* O // σ ≠ τ}, eig C (actT D) σ.1 with hRdef
  have hSle : S ≤ eig C (actT D) τ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hue i
  have hdisj : Disjoint (eig C (actT D) τ) R :=
    (hind τ).mono_right (iSup_le fun σ => le_iSup₂_of_le (f := fun j (_ : j ≠ τ) => eig C (actT D) j) σ.1 σ.2 le_rfl)
  have htop' : eig C (actT D) τ ⊔ R = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← htop]
    refine iSup_le fun σ => ?_
    by_cases hσ : σ = τ
    · subst hσ
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup (fun σ : {σ : Λ →+* O // σ ≠ τ} => eig C (actT D) σ.1) ⟨σ, hσ⟩)
  have hS : ∀ z, z ∈ eigPart C (actT D) τ ⊤ → z ∈ S := by
    intro z hz
    rw [← hu] at hz
    exact Submodule.span_le_restrictScalars O C _ hz
  have hall : (⊤ : Submodule C (Fin h → C)) ≤ S ⊔ R := by
    rw [← (Pi.basisFun C (Fin h)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hej : (Pi.basisFun C (Fin h) j) ∈ eig C (actT D) τ ⊔ R := by
      rw [htop']
      trivial
    obtain ⟨y, hy, r, hr, hyr⟩ := Submodule.mem_sup.1 hej
    have hy' : y ∈ eigPart C (actT D) τ ⊤ := by
      refine Submodule.mem_inf.2 ⟨hy, ?_⟩
      refine Submodule.mem_sup.2 ⟨Pi.basisFun C (Fin h) j, ⟨Pi.single j 1, trivial, ?_⟩, -r,
        Submodule.neg_mem _ hr, by rw [← hyr]; abel⟩
      funext k
      by_cases hk : k = j
      · subst hk
        simp [incl_apply']
      · simp [incl_apply', Pi.single_apply, hk]
    exact Submodule.mem_sup.2 ⟨y, hS y hy', r, hr, hyr⟩
  refine le_antisymm hSle fun z hz => ?_
  have hz' : z ∈ (S ⊔ R) ⊓ eig C (actT D) τ := ⟨hall trivial, hz⟩
  rwa [sup_inf_assoc_of_le R hSle, hdisj.symm.eq_bot, sup_bot_eq] at hz'
end GlobalTheory.DetInv
