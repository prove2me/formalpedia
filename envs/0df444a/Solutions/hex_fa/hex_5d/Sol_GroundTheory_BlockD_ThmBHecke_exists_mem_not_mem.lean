-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.exists_mem_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T04:50:23.703646+00:00
-- url     : https://prove2.me/submissions/1828d81b-a599-4099-8bac-00313cbf77bb

import Definitions.hex_42.hex_0b.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeIdem
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GroundTheory.BlockD GroundTheory.BlockD.ThmBHecke HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct NumberField.AdeleRing

theorem aux_single {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    (finSingleOne w : FiniteAdeleRing (𝓞 K) K) * finSingleOne w = finSingleOne w := by
  classical
  refine RestrictedProduct.ext _ _ (fun u => ?_)
  show (Pi.single (M := fun u : HeightOneSpectrum (𝓞 K) ↦ u.adicCompletion K) w 1) u
      * (Pi.single (M := fun u : HeightOneSpectrum (𝓞 K) ↦ u.adicCompletion K) w 1) u
      = (Pi.single (M := fun u : HeightOneSpectrum (𝓞 K) ↦ u.adicCompletion K) w 1) u
  by_cases h : u = w
  · subst h; rw [Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne h, mul_zero]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped TensorProduct NumberField.AdeleRing
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  GroundTheory.Global.SemiLocal
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {P w : HeightOneSpectrum (𝓞 E)} (h : w ≠ P) :
    ∃ x : 𝓞 E, x ∈ w.asIdeal ∧ x ∉ P.asIdeal  := by
  have hne : w.asIdeal ≠ P.asIdeal := fun e => h (HeightOneSpectrum.ext e)
  have hnle : ¬ w.asIdeal ≤ P.asIdeal := fun hle =>
    hne ((w.isMaximal).eq_of_le P.isPrime.ne_top hle)
  exact SetLike.not_le_iff_exists.1 hnle

