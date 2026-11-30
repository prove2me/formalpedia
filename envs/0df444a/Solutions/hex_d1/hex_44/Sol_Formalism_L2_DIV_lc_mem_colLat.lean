-- Prove2me | solution 1 for Formalism.L2.DIV.lc_mem_colLat
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:11:02.715698+00:00
-- url     : https://prove2.me/submissions/91be0238-d9e6-42cb-969d-31da406e097d

import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem _root_.solution (B : GL (Fin n) K) (x : Fin n → K) :
    x ∈ colLat B ↔ ∀ a, (((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x) a ∈ (1 : Submodule (𝓞 K) K)  := by
  have hspan : x ∈ colLat B ↔ ∃ c : Fin n → 𝓞 K, (B : Matrix (Fin n) (Fin n) K) *ᵥ (fun i => (c i : K)) = x := by
    unfold colLat
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr (fun c => ?_)
    have : ∑ i, c i • (fun a => (B : Matrix (Fin n) (Fin n) K) a i)
        = (B : Matrix (Fin n) (Fin n) K) *ᵥ (fun i => (c i : K)) := by
      funext a
      rw [Finset.sum_apply]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Algebra.smul_def]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [this]
  have h1 : ∀ z : K, z ∈ (1 : Submodule (𝓞 K) K) ↔ ∃ r : 𝓞 K, (r : K) = z := by
    intro z; rw [Submodule.one_eq_range]; rfl
  rw [hspan]
  constructor
  · rintro ⟨c, rfl⟩ a
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, h1]
    exact ⟨c a, rfl⟩
  · intro h
    choose c hc using fun a => (h1 _).mp (h a)
    refine ⟨c, ?_⟩
    have : (fun i => (c i : K)) = ((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ x := funext hc
    rw [this, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

