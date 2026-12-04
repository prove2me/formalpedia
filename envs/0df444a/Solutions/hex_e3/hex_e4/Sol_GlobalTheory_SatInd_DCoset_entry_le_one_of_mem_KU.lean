-- Prove2me | solution 1 for GlobalTheory.SatInd.DCoset.entry_le_one_of_mem_KU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:40:40.962112+00:00
-- url     : https://prove2.me/submissions/65fb78a4-4ab7-414e-bf89-2dc0229b17c4

import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
noncomputable section
open GlobalTheory GlobalTheory.SatInd GlobalTheory.SatInd.DCoset
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.SatInd.DCoset
theorem _root_.solution {σ : K →+* K} {n : ℕ} {a : GU σ n} (ha : a ∈ KU σ n) (i j : Fin n) :
    (Valued.v : Valuation K (WithZero (Multiplicative ℤ)))
      (((a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j) ≤ 1 := by
  rw [KU, Subgroup.mem_subgroupOf, intPts, Subgroup.mem_inf] at ha
  obtain ⟨g, hg⟩ := ha.2
  have h : ((a : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) i j =
      ((g : Matrix (Fin n) (Fin n) (intL K)) i j : K) := by rw [← hg]; rfl
  rw [h]
  exact (Valuation.mem_integer_iff _ _).1 (((g : Matrix (Fin n) (Fin n) (intL K)) i j).2)
end GlobalTheory.SatInd.DCoset
