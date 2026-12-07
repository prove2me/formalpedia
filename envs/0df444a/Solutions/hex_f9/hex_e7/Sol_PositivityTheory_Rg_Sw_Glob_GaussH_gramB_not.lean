-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.GaussH.gramB_not
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:37:01.358185+00:00
-- url     : https://prove2.me/submissions/2db17d15-d05f-4246-a9f7-549d4c327914

import Definitions.hex_43.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussSt
import Definitions.hex_48.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussA
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
namespace PositivityTheory.Rg.Sw.Glob.GaussH
variable {m n : ℕ}
theorem evX_Qb (ε : Fin m → Bool) (b : Bool) (i j : Fin n) (u : Fin m → Fin n → ℂ) :
    evX (Qb ε b i j) u = ∑ a ∈ Finset.univ.filter (fun a => ε a = b), star (u a i) * u a j := by
  simp [evX, Qb, map_sum]
end PositivityTheory.Rg.Sw.Glob.GaussH
end
end
section
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
namespace PositivityTheory.Rg.Sw.Glob.GaussH
variable {m n : ℕ}
theorem gramB_apply (ε : Fin m → Bool) (b : Bool) (u : Fin m → Fin n → ℂ) (i j : Fin n) :
    gramB ε b u i j = ∑ a ∈ Finset.univ.filter (fun a => ε a = b), star (u a i) * u a j := evX_Qb ε b i j u
end PositivityTheory.Rg.Sw.Glob.GaussH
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
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GaussH
variable {m n : ℕ}
theorem solution (ε : Fin m → Bool) (b : Bool) (u : Fin m → Fin n → ℂ) :
    gramB (fun a => !ε a) b u = gramB ε (!b) u := by
  ext i j
  simp only [gramB_apply]
  refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
  cases ε a <;> cases b <;> simp
