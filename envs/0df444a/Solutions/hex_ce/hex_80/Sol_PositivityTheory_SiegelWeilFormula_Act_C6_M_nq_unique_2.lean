-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.Act.C6.M.nq_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:47:04.774294+00:00
-- url     : https://prove2.me/submissions/c90d8da1-fa3a-4867-89fb-268b052233b7

import Definitions.hex_11.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_UpperBlockRankOneUpdate
import Definitions.hex_b9.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IncMTranspose
import Definitions.hex_8a.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ShiftCoordinatesColumn
import Theorems.hex_6d.hex_d7.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_M_columnBlock
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e2.hex_84.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_Bq_NQ_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.SiegelWeilFormula.Act.C4.Bq
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6 PositivityTheory.SiegelWeilFormula.Act.C6.M
variable {R : Type} [CommRing R] (s : R →+* R) (e : R) {n : ℕ} (i₀ : Fin n)
variable {s e i₀}
namespace PositivityTheory.SiegelWeilFormula.Act.C6.M
theorem _root_.solution (hs : ∀ a, s (s a) = a) (he : e * e = 1) (hse : s e = e)
    {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R} (hM : U s e M) (hN : U s e N)
    (hMq : NQ (Sum.inl i₀) (Sum.inr i₀) M) (hNq : NQ (Sum.inl i₀) (Sum.inr i₀) N)
    (hrow : ∀ c, M (Sum.inl i₀) c = N (Sum.inl i₀) c) : M = N := by
  obtain ⟨hM1, hM2, hM3⟩ := columnBlock hs he hse hM hMq
  obtain ⟨hN1, hN2, hN3⟩ := columnBlock hs he hse hN hNq
  have hinj : Function.Injective s := fun a b h => by rw [← hs a, h, hs b]
  ext r c
  by_cases hrx : r = Sum.inl i₀
  · subst hrx; exact hrow c
  by_cases hcy : c = Sum.inr i₀
  · subst hcy
    rcases r with k | k
    · have hk : k ≠ i₀ := fun h => hrx (by rw [h])
      exact hinj (by rw [hM3 k hk, hN3 k hk, hrow])
    · by_cases hk : k = i₀
      · subst hk; rw [hM1, hN1]
      · exact hinj (by rw [hM2 k hk, hN2 k hk, hrow])
  · rw [NQ.apply hMq (Or.inr ⟨hcy, hrx⟩), NQ.apply hNq (Or.inr ⟨hcy, hrx⟩)]
end PositivityTheory.SiegelWeilFormula.Act.C6.M
