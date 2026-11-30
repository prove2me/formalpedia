-- Prove2me | solution 1 for LatinQuarter.cornerSet_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:22:41.783699+00:00
-- url     : https://prove2.me/submissions/ed1811a2-c1e7-4370-bff3-08db069c78de

module
public import Definitions.hex_0f.hex_22.Def_LeanPool_LatinQuarter_Cyclic
public import Definitions.hex_2f.hex_e7.Def_LeanPool_LatinQuarter_Budget
public import Definitions.hex_34.hex_06.Def_LeanPool_LatinQuarter_CornerSize
public import Theorems.hex_aa.hex_28.Thm_LatinQuarter_chosenSquare_clue
public import Theorems.hex_dc.hex_2e.Thm_LatinQuarter_chosenSquare_free
public import Theorems.hex_23.hex_93.Thm_LatinQuarter_chosenSquare_one
public import Theorems.hex_d1.hex_51.Thm_LatinQuarter_mem_completions
public import Theorems.hex_ad.hex_b2.Thm_LatinQuarter_mem_cornerSet
public import Theorems.hex_eb.hex_0e.Thm_LatinQuarter_quarter_eq
attribute [local simp] LatinQuarter.chosenSquare_clue
attribute [local simp] LatinQuarter.chosenSquare_free
attribute [local simp] LatinQuarter.chosenSquare_one
attribute [local simp] LatinQuarter.mem_completions
attribute [local simp] LatinQuarter.mem_cornerSet



set_option autoImplicit true
@[expose] public section
public section
open LatinQuarter
namespace LatinQuarter
theorem _root_.solution (n : ℕ) : (cornerSet n).card ≤ n * n / 4 := by
  classical
  have hk : n / 2 ≤ n := by omega
  have hh : n - n / 2 ≤ n / 2 + 1 := by omega
  have hkh : n / 2 ≤ n - n / 2 := by omega
  let f : {p : Cell n // p ∈ cornerSet n} → Fin (n / 2) × Fin (n - n / 2) :=
    fun p => if hp : p.val.1.val + p.val.2.val < n / 2 then
      (⟨p.val.1.val, by omega⟩, ⟨p.val.2.val, by omega⟩)
    else
      (⟨p.val.1.val - (n - n / 2), by
        have hr := p.val.1.isLt
        have hc := p.val.2.isLt
        have hm := (mem_cornerSet _ _).mp p.property
        omega⟩,
       ⟨p.val.2.val - n / 2, by
        have hr := p.val.1.isLt
        have hc := p.val.2.isLt
        have hm := (mem_cornerSet _ _).mp p.property
        omega⟩)
  have hf : Function.Injective f := by
    rintro ⟨⟨pr, pc⟩, hp⟩ ⟨⟨qr, qc⟩, hq⟩ he
    have hp' := (mem_cornerSet pr pc).mp hp
    have hq' := (mem_cornerSet qr qc).mp hq
    have hpr := pr.isLt
    have hpc := pc.isLt
    have hqr := qr.isLt
    have hqc := qc.isLt
    dsimp [f] at he
    split_ifs at he with hp0 hq0 hq0
    all_goals
      have he1 := congrArg (fun x : Fin (n / 2) × Fin (n - n / 2) => x.1.val) he
      have he2 := congrArg (fun x : Fin (n / 2) × Fin (n - n / 2) => x.2.val) he
      simp only at he1 he2
      apply Subtype.ext
      change (pr, pc) = (qr, qc)
      apply Prod.ext <;> apply Fin.ext <;> dsimp only at * <;> omega
  have hc := Fintype.card_le_of_injective f hf
  rw [quarter_eq]
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using hc
end LatinQuarter
