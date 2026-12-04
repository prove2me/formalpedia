-- Prove2me | solution 1 for Formalism.L2.Col.Deco.IsUp.top_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:44:08.211169+00:00
-- url     : https://prove2.me/submissions/d0345493-82ef-43b8-a654-3f9fdb785e8e

import Mathlib
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_Columns_AtTOwedV
import Theorems.hex_15.hex_34.Thm_Formalism_L2_Col_Deco_IsUp_sameAt
import Theorems.hex_b3.hex_b3.Thm_Formalism_L2_Col_Deco_IsUp_f_ne
import Theorems.hex_fb.hex_df.Thm_Formalism_L2_Col_Deco_IsUp_be_eq
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_7e.hex_e8.Thm_Formalism_L2_Col_conjP_conjP_eq
import Theorems.hex_74.hex_bb.Thm_Formalism_L2_Col_isUnimodular_eq_of_sameAt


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
theorem _root_.solution {d d₂ d₁ e₁ : Deco E n ST SG} (hd : d.Ok) (hd₂ : d₂.Ok) (hd₁ : d₁.Ok) (he₁ : e₁.Ok)
    {P P' : ST} (hP : MoveHyp ST SG P) (hP' : MoveHyp ST SG P') (hne : P ≠ P') {q q' : 𝓞 E}
    (h1 : Deco.IsUp P q d d₁) (h2 : Deco.IsUp P' q' d₂ d₁) (k1 : Deco.IsUp P q d e₁)
    (k2 : Deco.IsUp P' q' d₂ e₁) : d₁ = e₁ := by
  have hne1 : P'.1 ≠ P.1 := fun h => hne (Subtype.ext h).symm
  have atP' : SameAt P'.1 d₁.N e₁.N := (h1.sameAt hd hP hne1 (hP.st P')).symm.trans (k1.sameAt hd hP hne1 (hP.st P'))
  ext1
  · refine isUnimodular_eq_of_sameAt hd₁.uni he₁.uni fun Q => ?_
    by_cases c1 : Q = P'.1
    · exact Or.inl (c1 ▸ atP')
    · by_cases c2 : Q = conjPrime₂ P'.1
      · right
        rw [c2, conjP_conjP_eq]
        exact atP'
      · exact Or.inl ((h2.sameAt hd₂ hP' c1 c2).symm.trans (k2.sameAt hd₂ hP' c1 c2))
  · funext Q
    by_cases c : Q = P'
    · subst c
      rw [h1.f_ne hne.symm, k1.f_ne hne.symm]
    · rw [h2.f_ne c, k2.f_ne c]
  · rw [h1.be_eq, k1.be_eq]
end Deco.IsUp
end Formalism.L2.Col
