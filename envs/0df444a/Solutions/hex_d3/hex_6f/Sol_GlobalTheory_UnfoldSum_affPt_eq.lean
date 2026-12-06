-- Prove2me | solution 1 for GlobalTheory.UnfoldSum.affPt_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:21.052115+00:00
-- url     : https://prove2.me/submissions/a3cab8b7-96d9-4194-a596-7e73d7c628b6

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSumStatement
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberField
import Theorems.hex_34.hex_9b.Thm_GlobalTheory_UnfoldSum_unfoldingAffineLinearMap_apply_single
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
end
end
section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.UnfoldSum
section Coord
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
end Coord
end GlobalTheory.UnfoldSum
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
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.UnfoldSum
variable {E k : Type} [Field E] [Field k] (ι : E →+* k)
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c n n' : ℕ}
  {d : U ≃ Fin n} {d' : U' ≃ Fin n'} {e : U ⊕ Fin c ≃ Fin (n + c)} {e' : U' ⊕ Fin (c + 1) ≃ Fin (n' + (c + 1))}
theorem solution (hc : 1 ≤ c) (he : IsOrd (yPos (fun a => (d a).val) n) e)
    (he' : IsOrd (yPos (fun a => (d' a).val) n') e') (x₀ : (Fin n' → E) →ₗ[E] (Fin n → E))
    (t : Loc.FC n' (c + 1) n c → E) :
    affPt 1 (toLoc ι d d' x₀) (fun rs => ι (t (freeEquiv hc he he' rs))) = toLoc ι e e' (Loc.xx1 x₀ t) := by
  classical
  ext r s
  have hF := free_iff hc he he' (r, s)
  simp only [toLoc, unfoldingAffineLinearMap_apply_single]
  by_cases h : Free 1 (r, s)
  · have hf := hF.1 h
    rw [dif_pos hf]
    simp only [affPt, Matrix.add_apply, Matrix.of_apply, dif_pos h]
    have hb : basePt c (toLoc ι d d' x₀) r s = 0 := by
      rcases r with r | l <;> rcases s with s | i
      · simp [Free] at h
      · simp [basePt]
      · simp [Free] at h
      · simp only [Free] at h
        simp [basePt, Fin.val_eq_val, h.ne]
    rw [hb, zero_add]; rfl
  · have hf : ¬ Loc.IsFree n' n c (e r).val (e' s).val := fun h' => h (hF.2 h')
    rw [dif_neg hf]
    simp only [affPt, Matrix.add_apply, Matrix.of_apply, dif_neg h, add_zero]
    rcases r with r | l <;> rcases s with s | i
    · have hs : (e' (.inl s)).val < n' := by rw [ord_inl' he']; exact (d' s).2
      have hl : (e (.inl r)).val < n := by rw [ord_inl he]; exact (d r).2
      rw [dif_pos hs, dif_pos hl]
      have h1 : (⟨(e (.inl r)).val, hl⟩ : Fin n) = d r := Fin.ext (ord_inl he r)
      have h2 : (⟨(e' (.inl s)).val, hs⟩ : Fin n') = d' s := Fin.ext (ord_inl' he' s)
      rw [h1, h2]
      simp [basePt, LinearMap.toMatrix'_apply, toLoc]
    · have hs : ¬ (e' (.inr i)).val < n' := by rw [ord_inr' he']; omega
      have hl : (e (.inl r)).val < n := by rw [ord_inl he]; exact (d r).2
      rw [dif_neg hs, if_neg (by rw [ord_inr' he']; omega)]
      simp [basePt]
    · have hs : (e' (.inl s)).val < n' := by rw [ord_inl' he']; exact (d' s).2
      have hl : ¬ (e (.inr l)).val < n := by rw [ord_inr he]; omega
      rw [dif_pos hs, dif_neg hl]
      simp [basePt]
    · have hs : ¬ (e' (.inr i)).val < n' := by rw [ord_inr' he']; omega
      rw [dif_neg hs]
      simp only [ord_inr he, ord_inr' he', basePt]
      simp [Fin.val_eq_val]
