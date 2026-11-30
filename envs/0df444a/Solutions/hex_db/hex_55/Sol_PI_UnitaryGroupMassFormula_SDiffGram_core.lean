-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.SDiffGram.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:09:37.818433+00:00
-- url     : https://prove2.me/submissions/db7b8dbc-9820-44a1-83b7-b1807606bcec

import Definitions.hex_dd.hex_82.Def_Formalism_PeriodIntegrals_SDiffGram
import Definitions.hex_75.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramDifferenceRenaming_RenGramRhs
import Definitions.hex_ea.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramDifferenceRenaming_SDiffGramMain
import Theorems.hex_ff.hex_02.Thm_PI_UnitaryGroupMassFormula_SDiffGram_block_simeq
import Theorems.hex_fa.hex_50.Thm_PI_UnitaryGroupMassFormula_SDiffGram_numbering
import Theorems.hex_27.hex_7f.Thm_PI_UnitaryGroupMassFormula_SDiffGram_cross
import Theorems.hex_b1.hex_da.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_good_add
import Theorems.hex_95.hex_90.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_good_sub
import Theorems.hex_13.hex_ed.Thm_PI_UnitaryGroupMassFormula_CubeRelationOfParallelogram_simeq_iff_good
import Theorems.hex_70.hex_71.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_X
import Theorems.hex_f6.hex_de.Thm_PI_UnitaryGroupMassFormula_PhDualGram_ren_be
import Theorems.hex_6b.hex_95.Thm_PI_UnitaryGroupMassFormula_PhDualGram_simeq_ren
import Theorems.hex_9f.hex_d7.Thm_PI_UnitaryGroupMassFormula_SDiffGram_PhOn_eq
import Theorems.hex_24.hex_00.Thm_PI_UnitaryGroupMassFormula_SDiffGram_gr_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.SDiffGram
open PI.FglGram MvPowerSeries
open PI.UnitaryGroupMassFormula.PhDualGram (ren ren_X simeq_ren ren_be)
open PI.UnitaryGroupMassFormula.CubeRelationOfParallelogram (Good simeq_iff_good good_add good_sub)
variable {p : ℕ} [Fact p.Prime] {l ex ph : PowerSeries ℂ_[p]}
namespace PI.UnitaryGroupMassFormula.SDiffGram
theorem _root_.solution (hl0 : PowerSeries.constantCoeff l = 0) (hex0 : PowerSeries.constantCoeff ex = 0)
    {S : Set (ℂ_[p] × ℂ_[p])} (h0 : (0 : ℂ_[p] × ℂ_[p]) ∈ S) (hsw : ∀ α ∈ S, α.swap ∈ S)
    (hadd : ∀ α ∈ S, ∀ β ∈ S, α + β ∈ S) (hmul : ∀ α ∈ S, ∀ β ∈ S, α * β ∈ S)
    (hG : ∀ (κ : Type) [Fintype κ] (k : ℕ) (A : Fin k → κ → ℂ_[p] × ℂ_[p]), (∀ j i, A j i ∈ S) →
      Simeq (PhOn l ex ph A) (GramRhs l ex ph A))
    (hconj : ∀ α ∈ S, Simeq (be l ex ph (mulBy l ex α.1 (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])
        (be l ex ph (Xv 0) (mulBy l ex α.2 (Xv 1))))
    {κ ι ι' : Type} [Fintype κ] [Fintype ι] [Fintype ι']
    (a : ι → κ → ℂ_[p] × ℂ_[p]) (a' : ι' → κ → ℂ_[p] × ℂ_[p])
    (ha : ∀ e k, a e k ∈ S) (ha' : ∀ e k, a' e k ∈ S) :
    Simeq (PhOn l ex ph (Sum.elim a a') - PhVF l ex ph a (fun e => X (Sum.inl e)) -
        PhVF l ex ph a' (fun e => X (Sum.inr e))) (sdRF l ex ph a a') ∧
    Simeq (PhOn l ex ph (Sum.elim a a') - PhVF l ex ph a (fun e => X (Sum.inl e)) -
        PhVF l ex ph a' (fun e => X (Sum.inr e))) (sdRF' l ex ph a a') := by
  obtain ⟨E, eι, eι', hll, hrr, hlr, hrl⟩ := numbering ι ι'
  have hS : ∀ x k, Sum.elim a a' x k ∈ S := by
    rintro (e | e) k
    exacts [ha e k, ha' e k]
  have hF := block_simeq hl0 hex0 hG E (fun x => x) (Sum.elim a a') hS
  rw [gr_split (E := E) eι eι' hll hrr hlr hrl a a'] at hF
  have hA := block_simeq hl0 hex0 hG eι (fun i => (Sum.inl i : ι ⊕ ι')) a ha
  have hA' := block_simeq hl0 hex0 hG eι' (fun g => (Sum.inr g : ι ⊕ ι')) a' ha'
  have first : Good (PhOn l ex ph (Sum.elim a a') - PhVF l ex ph a (fun e => X (Sum.inl e)) -
      PhVF l ex ph a' (fun e => X (Sum.inr e)) - sdRF l ex ph a a') := by
    have g := good_sub (good_sub ((simeq_iff_good _ _).mp hF) ((simeq_iff_good _ _).mp hA))
      ((simeq_iff_good _ _).mp hA')
    rw [← PhOn_eq] at g
    convert g using 1
    abel
  refine ⟨first, ?_⟩
  have g := good_add first (cross hl0 hex0 h0 hsw hadd hmul hconj a a' ha ha')
  rw [simeq_iff_good]
  convert g using 1
  abel
end PI.UnitaryGroupMassFormula.SDiffGram
