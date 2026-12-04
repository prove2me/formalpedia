-- Prove2me | Theorems.hex_04.hex_56.Thm_UpperTheory_V_Ws_Pp_triSpec
-- name    : UpperTheory.V.Ws.Pp.triSpec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:42:53.623311+00:00
-- url     : https://prove2.me/theorems/04561977-0b65-513d-a951-05cb596b9d19
-- title:
--   Pp: tri Spec
-- statement:
--   The Pp construction uses the tri Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SymplecticIwahori/TriSpec.lean#L6-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/SymplecticIwahori/TriSpec.lean#L6-L35

import Definitions.hex_bf.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_AdjMulSelf
import Definitions.hex_f2.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_TriIwa
import Definitions.hex_24.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_ExtFg
import Definitions.hex_58.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SymplecticIwahori_TriSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Ws.Pp

theorem UpperTheory.V.Ws.Pp.triSpec :
    ∀ {ι A F K : Type} [CommRing A] [Field F] [Field K] [IsAlgClosed K] (M : ι → M4 A) (P : ι → Fin 4 → A[X]) (φ : A →+* F) (f : A →+* K) (h : M4 F), RingHom.ker φ ≤ RingHom.ker f → SpTri M P φ h → ∃ h' : M4 K, SpTri M P f h' := by sorry
