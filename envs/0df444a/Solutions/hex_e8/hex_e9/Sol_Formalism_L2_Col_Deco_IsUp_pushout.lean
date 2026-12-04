-- Prove2me | solution 1 for Formalism.L2.Col.Deco.IsUp.pushout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:10:44.51726+00:00
-- url     : https://prove2.me/submissions/4738c7ff-a6f3-4f09-8170-672cfb81619b

import Mathlib
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_Columns_AtTOwedV
import Theorems.hex_1b.hex_06.Thm_Formalism_L2_Col_Deco_Ok_up_rep
import Theorems.hex_38.hex_4d.Thm_Formalism_L2_Col_Deco_Ok_up_up_comm
import Theorems.hex_a3.hex_e5.Thm_Formalism_L2_Col_Deco_up_f_ne
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.IsUp
theorem _root_.solution {d₀ d d₂ : Deco E n ST SG} (hd₀ : d₀.Ok) {P P' : ST} (hP : MoveHyp ST SG P)
    (hP' : MoveHyp ST SG P') (hne : P ≠ P') {q q' : 𝓞 E} (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2)
    (hq' : q' ∈ P'.1.asIdeal) (hq2' : q' ∉ P'.1.asIdeal ^ 2) (h1 : Deco.IsUp P' q' d₀ d)
    (h2 : Deco.IsUp P q d₀ d₂) : ∃ d₁ : Deco E n ST SG, d₁.Ok ∧ Deco.IsUp P q d d₁ ∧ Deco.IsUp P' q' d₂ d₁ := by
  obtain ⟨x₀', hx₀', hfx₀', rfl⟩ := h1
  obtain ⟨x₀, hx₀, hfx₀, rfl⟩ := h2
  obtain ⟨x, hxQ, hx, hfx, e⟩ := hd₀.up_rep P q (hP'.st P).symm hx₀ hfx₀
  obtain ⟨x', hxQ', hx', hfx', e'⟩ := hd₀.up_rep P' q' (hP.st P').symm hx₀' hfx₀'
  rw [e, e']
  obtain ⟨-, -, -, -, ge⟩ := upN_spec hd₀.lat hd₀.uni P.1 hP.ne hx
  obtain ⟨-, -, -, -, ge'⟩ := upN_spec hd₀.lat hd₀.uni P'.1 hP'.ne hx'
  have hx1 : x ∈ upN P'.1.asIdeal d₀.N x' :=
    ge' (Submodule.smul_mono le_rfl (le_sup_left : d₀.N ≤ upA P'.1.asIdeal d₀.N x') hxQ)
  have hx1' : x' ∈ upN P.1.asIdeal d₀.N x :=
    ge (Submodule.smul_mono le_rfl (le_sup_left : d₀.N ≤ upA P.1.asIdeal d₀.N x) hxQ')
  have ok2 : (d₀.up P q x).Ok := hd₀.up P hP hq hq2 hx hfx
  have f2 : (d₀.up P q x).f P' x' = 1 := by
    rw [Deco.up_f_ne _ _ _ _ hne.symm]
    exact hfx'
  have f1 : (d₀.up P' q' x').f P x = 1 := by
    rw [Deco.up_f_ne _ _ _ _ hne]
    exact hfx
  exact ⟨(d₀.up P q x).up P' q' x', ok2.up P' hP' hq' hq2' hx1' f2,
    ⟨x, hx1, f1, hd₀.up_up_comm hP hP' hne q q' hx hx' hx1 hx1'⟩, ⟨x', hx1', f2, rfl⟩⟩
end Deco.IsUp
end Formalism.L2.Col
