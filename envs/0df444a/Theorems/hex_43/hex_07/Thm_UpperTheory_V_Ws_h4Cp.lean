-- Prove2me | Theorems.hex_43.hex_07.Thm_UpperTheory_V_Ws_h4Cp
-- name    : UpperTheory.V.Ws.h4Cp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:25.80385+00:00
-- url     : https://prove2.me/theorems/43071668-99fc-5f1e-b82f-197cf0c3bd81
-- title:
--   Ws: h4 Cp
-- statement:
--   The Ws construction uses the h4 Cp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/CharpolyFlag.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/CharpolyFlag.lean#L36-L53

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_7b.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_StabilizerIndexBounds_CharpolyFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial Matrix UpperTheory.V

theorem UpperTheory.V.Ws.h4Cp :
    ∀ (l : ℕ) [Fact l.Prime] (F : W.GFrame l) (O : Type) [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (n : ℕ)
      (r : W.Resid F O n) (x : W.Point r),
      (∀ g, (W.mat x.ρ g).charpoly.map (PowerSeries.constantCoeff : x.A →+* x.K) =
        ∏ i, ((X : Polynomial x.K) - C (algebraMap (ResidueField O) x.K ((r.chib i g : (ResidueField O)ˣ) : ResidueField O)))) ∧
      ∀ v g, (W.mat x.ρ (F.φ v g)).charpoly = ∏ i, ((X : Polynomial x.A) - C ((x.ψ v i g : x.Aˣ) : x.A)) := by sorry
