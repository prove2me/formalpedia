-- Prove2me | solution 1 for Formalism.L2.Col.locP_kerAt_eq_of_sameAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:24:53.179087+00:00
-- url     : https://prove2.me/submissions/df9ff512-06af-4dc2-a9e4-efc2df97e76b

import Mathlib
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_Columns_AtTOwedV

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
theorem _root_.solution {d d₁ : Deco E n ST SG} (hd : d.Ok) (hd₁ : d₁.Ok) (P' : ST)
    (hs : SameAt P'.1 d.N d₁.N) (hf : d₁.f P' = d.f P') :
    localization₂ P'.1.asIdeal (d.kerAt P') = localization₂ P'.1.asIdeal (d₁.kerAt P') := by
  obtain ⟨a, ha, a', ha', h1, h2⟩ := hs
  apply le_antisymm
  · refine localization_le_of_smul_mem ha' fun x hx => ?_
    obtain ⟨hxN, hx0⟩ := (hd.mem_kerAt P' x).1 hx
    rw [hd₁.mem_kerAt, hf, hd.f_smul P' a' x (le_locP _ _ hxN), hx0, mul_zero]
    exact ⟨h2 x hxN, rfl⟩
  · refine localization_le_of_smul_mem ha fun x hx => ?_
    obtain ⟨hxN, hx0⟩ := (hd₁.mem_kerAt P' x).1 hx
    rw [hd.mem_kerAt, ← hf, hd₁.f_smul P' a x (le_locP _ _ hxN), hx0, mul_zero]
    exact ⟨h1 x hxN, rfl⟩
end Formalism.L2.Col
