-- Prove2me | solution 1 for GlobalTheory.Mem.R3.TwistedPlaceExtensions.over_conjPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T21:01:51.570144+00:00
-- url     : https://prove2.me/submissions/f83206d7-5641-4411-a2b3-14536d779a35

import Mathlib
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_f6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ComplexSidePlacesIffMemNonzeroIndexPlaces
import Definitions.hex_7c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZeroContentPlacesIffOverOfNonvanishing
import Theorems.hex_11.hex_2f.Thm_GlobalTheory_Mem_R3_TwistedPlaceExtensions_mem_conjPl_iff
import Theorems.hex_4c.hex_43.Thm_GlobalTheory_Mem_R3_TwistedPlaceExtensions_coe_cO_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.TwistedPlaceExtensions
namespace GlobalTheory.Mem.R3.TwistedPlaceExtensions
theorem _root_.solution {D D' : D7} {P : HeightOneSpectrum (𝓞 D.what₂.LL)} {P' : HeightOneSpectrum (𝓞 D'.what₂.LL)}
    (h : ∀ (x : 𝓞 D.what₂.LL) (x' : 𝓞 D'.what₂.LL), D.what₂.embLL (x : D.what₂.LL) = D'.what₂.embLL (x' : D'.what₂.LL) →
      (x ∈ P.asIdeal ↔ x' ∈ P'.asIdeal)) (x : 𝓞 D.what₂.LL) (x' : 𝓞 D'.what₂.LL)
    (hx : D.what₂.embLL (x : D.what₂.LL) = D'.what₂.embLL (x' : D'.what₂.LL)) :
    x ∈ (Formalism.DivisionValues.conjPl P).asIdeal ↔ x' ∈ (Formalism.DivisionValues.conjPl P').asIdeal := by
  rw [mem_conjPl_iff, mem_conjPl_iff]
  apply h
  rw [coe_cO_symm, coe_cO_symm, D.starLL_cx, D'.starLL_cx, hx]
end GlobalTheory.Mem.R3.TwistedPlaceExtensions
