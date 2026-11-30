-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.MatRead.exists_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:33:35.222842+00:00
-- url     : https://prove2.me/submissions/5e92d30e-bac8-417a-a6b6-cb5343ff3615

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJLowerUniSwap
import Theorems.hex_5f.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_MatRead_det_of_key
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.MatRead
private theorem minor_col_lemma {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (hX : IsLowerUni X)
    (S I : Finset (Fin N)) (a b : Fin N) (hb : b ∈ S) (hIS : I.erase a = S.erase b)
    (hcol : ∀ d ∈ I, d ≠ a → X d b = 0) (k : ℕ) (hI : I.card = k) (hS : S.card = k)
    (p q : Fin k) (hp : I.orderEmbOfFin hI p = a) (hq : S.orderEmbOfFin hS q = b) :
    (X.submatrix (I.orderEmbOfFin hI) (S.orderEmbOfFin hS)).det = (-1) ^ ((p : ℕ) + (q : ℕ)) * X a b := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := Finset.card_pos.mpr ⟨b, hb⟩; omega⟩
  have hcol' : ∀ i, i ≠ p → X (I.orderEmbOfFin hI i) b = 0 := by
    intro i hi
    refine hcol _ (Finset.orderEmbOfFin_mem I hI i) (fun h1 => hi ?_)
    apply (I.orderEmbOfFin hI).injective
    rw [h1, hp]
  have hT : (S.erase b).card = n := by
    rw [Finset.card_erase_of_mem hb, hS, Nat.add_sub_cancel]
  have hg' : ⇑(S.orderEmbOfFin hS) ∘ q.succAbove = (S.erase b).orderEmbOfFin hT := by
    apply Finset.orderEmbOfFin_unique hT
    · intro x
      rw [Function.comp_apply, Finset.mem_erase]
      exact ⟨fun h1 => Fin.succAbove_ne q x ((S.orderEmbOfFin hS).injective (h1.trans hq.symm)),
        Finset.orderEmbOfFin_mem S hS _⟩
    · exact (S.orderEmbOfFin hS).strictMono.comp (Fin.strictMono_succAbove q)
  have hg : ⇑(I.orderEmbOfFin hI) ∘ p.succAbove = (S.erase b).orderEmbOfFin hT := by
    apply Finset.orderEmbOfFin_unique hT
    · intro x
      rw [Function.comp_apply, ← hIS, Finset.mem_erase]
      exact ⟨fun h1 => Fin.succAbove_ne p x ((I.orderEmbOfFin hI).injective (h1.trans hp.symm)),
        Finset.orderEmbOfFin_mem I hI _⟩
    · exact (I.orderEmbOfFin hI).strictMono.comp (Fin.strictMono_succAbove p)
  have hdetT : (X.submatrix ((S.erase b).orderEmbOfFin hT) ((S.erase b).orderEmbOfFin hT)).det = 1 := by
    rw [det_of_key _ (fun i => (((S.erase b).orderEmbOfFin hT i : Fin N) : ℕ)) ?_ ?_]
    · exact Finset.prod_eq_one (fun i _ => hX.1 _)
    · intro i j hij
      exact ((S.erase b).orderEmbOfFin hT).injective (Fin.ext hij)
    · intro i j hij
      exact hX.2 _ _ hij
  rw [Matrix.det_succ_column _ q, Finset.sum_eq_single p]
  · have e1 : (X.submatrix (I.orderEmbOfFin hI) (S.orderEmbOfFin hS)) p q = X a b := by
      rw [Matrix.submatrix_apply, hp, hq]
    rw [e1, Matrix.submatrix_submatrix, hg, hg', hdetT, mul_one]
  · intro i _ hi
    rw [Matrix.submatrix_apply, hq, hcol' i hi, mul_zero, zero_mul]
  · intro h1
    exact absurd (Finset.mem_univ p) h1
end GlobalTheory.CompanionTheory.Ar.PB.PFl.MatRead
end
end

set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.MatRead
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.MatRead
theorem _root_.solution {N : ℕ} (S : Finset (Fin N)) (a b : Fin N) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ X : Matrix (Fin N) (Fin N) ℂ, IsLowerUni X → (∀ d ∈ S, d ≠ b → X d b = 0) →
      minorIJ X (insert a (S.erase b)) S = c * X a b := by
  have haS : a ∉ S.erase b := fun h1 => ha (Finset.mem_of_mem_erase h1)
  have hcard : (insert a (S.erase b)).card = S.card := by
    rw [Finset.card_insert_of_notMem haS, Finset.card_erase_of_mem hb]
    have := Finset.card_pos.mpr ⟨b, hb⟩
    omega
  obtain ⟨p, hp⟩ : ∃ p, (insert a (S.erase b)).orderEmbOfFin hcard p = a := by
    have h1 : a ∈ Set.range ((insert a (S.erase b)).orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_self _ _
    exact h1
  obtain ⟨q, hq⟩ : ∃ q, S.orderEmbOfFin rfl q = b := by
    have h1 : b ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hb
    exact h1
  refine ⟨(-1) ^ ((p : ℕ) + (q : ℕ)), pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero), fun X hX hcol => ?_⟩
  rw [minorIJ, dif_pos hcard]
  refine minor_col_lemma X hX S _ a b hb (Finset.erase_insert haS) ?_ _ hcard rfl p q hp hq
  intro d hd hda
  rcases Finset.mem_insert.mp hd with h1 | h1
  · exact absurd h1 hda
  · exact hcol d (Finset.mem_of_mem_erase h1) (Finset.ne_of_mem_erase h1)
end GlobalTheory.CompanionTheory.Ar.PB.PFl.MatRead
