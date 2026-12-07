-- Prove2me | solution 1 for UpperTheory.V.Ws.Chn.res_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:14:58.981191+00:00
-- url     : https://prove2.me/submissions/7c9c720e-f4ee-4d4e-a9aa-46ab2d9c03b6

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_16.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
import Definitions.hex_09.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ChainBetweenPairs
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Chn
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c}
namespace UpperTheory.V.Ws.Chn
theorem _root_.solution (T : Tower D) {k : Type} [Field k] {a : c.O →+* k} {W W' : Finset ℕ} (h : W ⊆ W')
    {s : PD T.ι (G T.F Ω) k} (hs : (T.fr W).IsRes a s) : (T.fr W').IsRes a s := by
  refine ⟨⟨hs.pair.mult, fun g hg => hs.pair.kill g ?_, hs.pair.nrm, hs.pair.low, hs.pair.flag, hs.pair.mu⟩,
    ⟨hs.res.diag, hs.res.char, hs.res.shape⟩, hs.cont⟩
  obtain ⟨A, h1, h2, h3⟩ := hg
  exact ⟨A, fun p hp => h1 p (Finset.insert_subset_insert l h hp), h2, h3⟩
end UpperTheory.V.Ws.Chn
