-- Prove2me | solution 1 for UpperTheory.V.Pa.Det.stableIff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T22:42:24.25323+00:00
-- url     : https://prove2.me/submissions/c4b2e44e-fa0c-4699-89a3-f23a1e062a82

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_39.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_DiscStIff
import Definitions.hex_c7.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_StableIff
import Theorems.hex_28.hex_9f.Thm_UpperTheory_V_Pa_Det_discStIff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa.Det
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ} {r : Resid F O n} (B : UniversalOrdinaryDeterminantRing r) (q : PrimeSpectrum B.B), B.IsStable q ↔ DiscSt B.u.D q.asIdeal := by
  intro l _ F O _ _ _ n r B q
  have hk : RingHom.ker (B.toKap q) = q.asIdeal := by
    rw [UniversalOrdinaryDeterminantRing.toKap, RingHom.ker_comp_of_injective _
      (algebraMap q.asIdeal.ResidueField (B.kap q)).injective,
      Ideal.ker_algebraMap_residueField]
  rw [← hk, Det.discStIff]
  rfl
end UpperTheory.V.Pa.Det
