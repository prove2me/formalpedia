-- Prove2me | solution 1 for Formalism.L2.Ker.xs_intU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:25:21.073389+00:00
-- url     : https://prove2.me/submissions/554c6399-4258-44b0-86b3-b7a3f9941fa8

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Theorems.hex_52.hex_6a.Thm_Formalism_L2_Ker_xs_elt
import Theorems.hex_13.hex_86.Thm_Formalism_L2_Ker_xs_one_sub
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.UG Formalism.UG.P Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a : Eˣ)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), P.asIdeal.under (𝓞 F) = v.asIdeal → P.valuation E (a : E) = 1) : locId E v a ∈ intU F E := by
  rw [intU, Submonoid.mem_units_iff]
  constructor
  · obtain ⟨t, ht, _⟩ := xs_elt v (a : E) (fun P hP => (h P hP).le)
    show (a : E) ⊗ₜ[F] Formalism.L2.G.sgl F v 1 + (1 : E) ⊗ₜ[F] (1 - Formalism.L2.G.sgl F v 1) ∈ RInt F E
    rw [← ht]
    exact add_mem t.2 (xs_one_sub v)
  · obtain ⟨t, ht, _⟩ := xs_elt v ((a⁻¹ : Eˣ) : E) (fun P hP => by rw [Units.val_inv_eq_inv_val, map_inv₀, h P hP, inv_one])
    show ((a⁻¹ : Eˣ) : E) ⊗ₜ[F] Formalism.L2.G.sgl F v 1 + (1 : E) ⊗ₜ[F] (1 - Formalism.L2.G.sgl F v 1) ∈ RInt F E
    rw [← ht]
    exact add_mem t.2 (xs_one_sub v)
end Formalism.L2.Ker
