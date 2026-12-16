-- Prove2me | solution 1 for Formalism.L2.KerInert.AdmGA.map_reE_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:32:35.010224+00:00
-- url     : https://prove2.me/submissions/ce9f1871-5495-472d-880b-cbe3ff84ddf1

import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3b.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.GlobalTheoryTheory.Comp
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.AdmGA
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E]
namespace Formalism.L2.KerInert.AdmGA
theorem _root_.solution {N : ℕ} (Lb : Submodule (𝓞 E) (Fin N → E)) :
    Lb.map (((Formalism.L2.PairingIndexBounds.F.reE (E := E) (rfl : N = N) : (Fin N → E) ≃ₗ[E] (Fin N → E)) :
      (Fin N → E) →ₗ[E] (Fin N → E)).restrictScalars (𝓞 E)) = Lb := by
  ext x
  show x ∈ Lb.map _ ↔ x ∈ Lb
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hx
    exact ⟨x, hx, rfl⟩
end Formalism.L2.KerInert.AdmGA
