-- Prove2me | solution 1 for OneTrap.Core.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:22:43.592526+00:00
-- url     : https://prove2.me/submissions/c7056d34-b28b-4f86-9b5e-3b50c0a7c7a4

import Mathlib
import Definitions.hex_43.hex_4e.Def_OneTrap_Core_Model
import Definitions.hex_f5.hex_be.Def_OneTrap_Core_Search

open MeasureTheory

namespace OneTrap.Core.LemmaB2

open OneTrap.Core

theorem eexp_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f g : Ω → EReal}
    (hfg : ∀ ω, f ω ≤ g ω) : eexp μ f ≤ eexp μ g := by
  unfold eexp
  apply EReal.sub_le_sub
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun ω => EReal.toENNReal_le_toENNReal (hfg ω))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono fun ω => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hfg ω)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem agentValue_eq (w : ℝ → ℝ) (T : ι → Box) {R : Finset ι} (x h h' : ℝ)
    (π : Policy Unit R) :
    agentValue w T (fun _ : Unit => (x, h')) π = agentValue w T (fun _ : Unit => (x, h)) π := by
  unfold agentValue
  congr 1
  funext ω
  unfold agentPay
  congr 2
  rcases (π.run ω.1 ω.2).2 with k | j <;> rfl

theorem principalValue_mono (w : ℝ → ℝ) (T : ι → Box) {R : Finset ι} (x h h' : ℝ)
    (hh : h ≤ h') (π : Policy Unit R) :
    principalValue w T (fun _ : Unit => (x, h)) π ≤
      principalValue w T (fun _ : Unit => (x, h')) π := by
  unfold principalValue
  apply eexp_mono
  intro ω
  unfold principalPay
  rcases (π.run ω.1 ω.2).2 with k | j
  · exact EReal.coe_le_coe_iff.mpr hh
  · exact le_rfl

end OneTrap.Core.LemmaB2

open OneTrap.Core OneTrap.Core.LemmaB2 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℝ → ℝ) (hw : IsEffContract w)
    (T : ι → Box) (R : Finset ι) (x h h' : ℝ) (hh : h ≤ h') :
    Ubell w T R x h' = Ubell w T R x h ∧ Pbell w T R x h ≤ Pbell w T R x h' := by
  have hA : ∀ π : Policy Unit R,
      agentValue w T (fun _ : Unit => (x, h')) π = agentValue w T (fun _ : Unit => (x, h)) π :=
    agentValue_eq w T x h h'
  have hopt : agentOptimal w T R (fun _ : Unit => (x, h')) =
      agentOptimal w T R (fun _ : Unit => (x, h)) := by
    ext π
    simp only [agentOptimal, hA]
  refine ⟨?_, ?_⟩
  · unfold Ubell
    simp only [hA]
  · unfold Pbell pfValue
    rw [hopt]
    refine sSup_le ?_
    rintro _ ⟨π, hπ, rfl⟩
    exact le_sSup_of_le ⟨π, hπ, rfl⟩ (principalValue_mono w T x h h' hh π)
