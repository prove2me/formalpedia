-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.exists_idealOfExponents_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:59:07.031717+00:00
-- url     : https://prove2.me/submissions/dd3ed058-19c7-4615-8437-b9ed7e939bab

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_68.hex_65.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFinite
import Theorems.hex_8f.hex_3b.Thm_GroundTheory_Global_HeckeCharacter_idealOfExponents_ne_bot
import Theorems.hex_01.hex_a9.Thm_GroundTheory_Global_HeckeCharacter_count_idealOfExponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
  MeasureTheory WithZero
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ n : HeightOneSpectrum (𝓞 K) →₀ ℤ, (∀ v, 0 ≤ n v) ∧ idealOfExponents n = I := by
  set n := countFinsupp (idealUnit I hI)
  have hn : ∀ v, n v = FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) := fun v ↦ rfl
  have hn0 : ∀ v, 0 ≤ n v := fun v ↦ by
    rw [hn]; exact FractionalIdeal.count_coe_nonneg K v I
  refine ⟨n, hn0, ?_⟩
  have h : idealUnit (idealOfExponents n) (idealOfExponents_ne_bot hn0) = idealUnit I hI := by
    rw [fractionalIdealUnits_eq_iff]
    intro v
    change FractionalIdeal.count K v ((idealOfExponents n : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)
    rw [count_idealOfExponents hn0, hn]
  exact FractionalIdeal.coeIdeal_injective (congrArg Units.val h)
end GroundTheory.Global.HeckeCharacter
