-- Prove2me | solution 1 for GlobalTheory.PdvKm.sDiv_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:54:38.481346+00:00
-- url     : https://prove2.me/submissions/a2dcf9e6-6034-4da0-ad3c-f2f36dcee47a

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
variable {D : D7} (hA : ∀ u i τ, i < D.R.m → Antitone (nuT D u i τ))
namespace GlobalTheory.PdvKm
theorem _root_.solution (u : D.what₂.Word) (μ μ' : D.what₂.Tup) (i : ℕ) (h : i < D.R.m) (τ : D.what₂.Tau) :
    (D.chTw u μ).sDiv i τ = (D.chTw u μ').sDiv i τ := by
  have h1 := (D.chTw u μ).sDiv_eq i h τ
  have h2 := (D.chTw u μ').sDiv_eq i h τ
  exact_mod_cast h1.trans h2.symm
end GlobalTheory.PdvKm
