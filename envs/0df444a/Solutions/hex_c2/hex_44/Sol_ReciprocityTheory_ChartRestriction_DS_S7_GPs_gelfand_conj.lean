-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.GPs.gelfand_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:37:58.180131+00:00
-- url     : https://prove2.me/submissions/eea4b6da-2a7a-4888-83e0-1731ff452846

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_b8.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPhi
import Definitions.hex_5b.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandPsA
import Theorems.hex_75.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_gel_alg
import Theorems.hex_df.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_opPow_tele
import Theorems.hex_95.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_opPow_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.S7.GPs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace ReciprocityTheory.ChartRestriction.DS.S7.GPs
theorem _root_.solution {V : Set (Matrix (Fin n) (Fin n) ℂ)} (hV : IsOpen V)
    (M : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hAB : A * B = 1) (hBA : B * A = 1) (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hN : ∀ a b, A * M a b * B = ∑ c, ∑ d, (P a c * Q d b) • M c d) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {f : Matrix (Fin n) (Fin n) ℂ → E} (hf : ContDiffOn ℂ ∞ f V) (m : ℕ) {z : Matrix (Fin n) (Fin n) ℂ}
    (hz : A * z * B ∈ V) :
    opGelfand (fun a b => Lhol (M a b)) m (fun y => f (A * y * B)) z =
      opGelfand (fun a b => Lhol (M a b)) m f (A * z * B) := by
  unfold opGelfand
  simp only [Finset.sum_apply]
  calc ∑ a, opPow (fun a b => Lhol (M a b)) m a a (fun y => f (A * y * B)) z
      = ∑ a, opPow (fun a b => Lhol (A * M a b * B)) m a a f (A * z * B) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [opPow_conj M A B hAB hBA f m a a]
    _ = ∑ a, ∑ c, ∑ d, (P a c * Q d a) • opPow (fun a b => Lhol (M a b)) m c d f (A * z * B) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact opPow_tele hV M (fun a b => A * M a b * B) P Q hN hPQ hQP hf m a a (A * z * B) hz
    _ = ∑ c, opPow (fun a b => Lhol (M a b)) m c c f (A * z * B) :=
        gel_alg P Q hQP (fun c d => opPow (fun a b => Lhol (M a b)) m c d f (A * z * B))
end ReciprocityTheory.ChartRestriction.DS.S7.GPs
