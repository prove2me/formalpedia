-- Prove2me | solution 1 for Formalism.L2.Ker.qe_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:43.050348+00:00
-- url     : https://prove2.me/submissions/fcaeff1b-37da-4259-b418-05351914ce64

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_0a.Thm_Formalism_L2_DIV_b_toRInt_alg
import Theorems.hex_d7.hex_7e.Thm_Formalism_UG_P_levelaf_denom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (y : (AfE F E)ˣ) (y₀ : RInt F E) (hy : (y₀ : AfE F E) = (y : AfE F E)) :
    ∃ D : 𝓞 F, D ≠ 0 ∧ toRInt F E (algebraMap (𝓞 F) (𝓞 E) D) ∈ Ideal.span {y₀} := by
  obtain ⟨d, hd, hdx⟩ := levelaf_denom (E := E) ((y⁻¹ : (AfE F E)ˣ) : AfE F E)
  refine ⟨d, hd, Ideal.mem_span_singleton'.2 ⟨⟨_, hdx⟩, Subtype.ext ?_⟩⟩
  show levelafC E d * ((y⁻¹ : (AfE F E)ˣ) : AfE F E) * (y₀ : AfE F E) =
    ((toRInt F E (algebraMap (𝓞 F) (𝓞 E) d) : RInt F E) : AfE F E)
  rw [hy, mul_assoc, Units.inv_mul, mul_one, b_toRInt_alg]
  rfl
end Formalism.L2.Ker
