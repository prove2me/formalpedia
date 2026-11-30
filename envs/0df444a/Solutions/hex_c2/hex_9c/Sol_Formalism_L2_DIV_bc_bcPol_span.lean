-- Prove2me | solution 1 for Formalism.L2.DIV.bc_bcPol_span
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:09:41.225495+00:00
-- url     : https://prove2.me/submissions/33264f37-da3b-43fc-835b-22586ed65f93

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MvPolynomial NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions

theorem aux_smul_int {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K') {σ : Type}
    (r : 𝓞 K) (F : MvPolynomial σ K) : ∃ s : 𝓞 K', MvPolynomial.map j (r • F) = s • MvPolynomial.map j F := by
  refine ⟨NumberField.RingOfIntegers.mapRingHom j r, ?_⟩
  ext m
  have e : MvPolynomial.coeff m (MvPolynomial.map j (r • F)) = j (r • MvPolynomial.coeff m F) := by
    rw [MvPolynomial.coeff_map]; rfl
  have e2 : MvPolynomial.coeff m ((NumberField.RingOfIntegers.mapRingHom j r) • MvPolynomial.map j F)
      = (NumberField.RingOfIntegers.mapRingHom j r) • j (MvPolynomial.coeff m F) := by
    have : MvPolynomial.coeff m ((NumberField.RingOfIntegers.mapRingHom j r) • MvPolynomial.map j F)
        = (NumberField.RingOfIntegers.mapRingHom j r) • MvPolynomial.coeff m (MvPolynomial.map j F) := rfl
    rw [this, MvPolynomial.coeff_map]
  rw [e, e2, Algebra.smul_def, Algebra.smul_def, map_mul]
  rfl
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
open Formalism.BasicNotions
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
theorem _root_.solution {σ : Type} (S : Set (MvPolynomial σ K)) :
    bcPol j (Submodule.span (𝓞 K) S) =
      Submodule.span (𝓞 K') ((fun F : MvPolynomial σ K => MvPolynomial.map j F) '' S)  := by
  unfold bcPol
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨F, hF, rfl⟩
    induction hF using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp only [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => simp only [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      obtain ⟨s, hs⟩ := aux_smul_int j r x
      show MvPolynomial.map j (r • x) ∈ Submodule.span (𝓞 K') _
      rw [hs]; exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

