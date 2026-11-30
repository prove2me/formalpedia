-- Prove2me | solution 1 for GlobalTheory.Doubling.HasIwasawa.hgtH_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:01.137053+00:00
-- url     : https://prove2.me/submissions/98e8daae-e8c5-4320-a225-1441c8d94dbd

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Theorems.hex_07.hex_94.Thm_GlobalTheory_Doubling_HasIwasawa_iwasawaOf
import Theorems.hex_39.hex_12.Thm_GlobalTheory_Doubling_IsIwasawa_iwAbs_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (ν : (R ⊗[F] E)ˣ →* ℝ≥0)
  (K : Subgroup (HA R σ Q))
variable {Q}
variable {σ ν K}
variable [TopologicalSpace R]
variable [IsTopologicalRing R] [FiniteDimensional F E]
variable [T2Space R]
variable (hν : Continuous ν) (hK : IsCompact (K : Set (HA R σ Q)))
include hν hK
open GlobalTheory.Doubling.HasIwasawa
variable (hI : HasIwasawa σ Q K)
include hI
namespace GlobalTheory.Doubling.HasIwasawa
theorem _root_.solution (p : siegelH R σ Q) (g : HA R σ Q) : hgtH σ Q ν K (p * g) = ν (aH R σ Q p) * hgtH σ Q ν K g :=
  IsIwasawa.iwAbs_left (hI.iwasawaOf hν hK) p g
end GlobalTheory.Doubling.HasIwasawa
