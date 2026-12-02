-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ddl_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T13:10:44.454539+00:00
-- url     : https://prove2.me/submissions/683ba0b5-b884-40e5-bf7a-0a8e7cd53b3f

import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {G : Type} [Group G] (y y' y'' η κ η' κ' g g' : G)
    (h1 : g * y' = y * η * κ) (h2 : g' * y'' = y * η' * κ') :
    κ⁻¹ * η⁻¹ * η' * κ' = y'⁻¹ * (g⁻¹ * g') * y'' := by
  have e1 : η * κ = y⁻¹ * g * y' := by rw [mul_assoc y⁻¹, h1]; group
  have e2 : η' * κ' = y⁻¹ * g' * y'' := by rw [mul_assoc y⁻¹, h2]; group
  calc κ⁻¹ * η⁻¹ * η' * κ' = (η * κ)⁻¹ * (η' * κ') := by group
    _ = _ := by rw [e1, e2]; group
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
