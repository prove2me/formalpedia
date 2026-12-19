-- Prove2me | Theorems.hex_0b.hex_5d.Thm_UpperTheory_V_Ws_Eb_tanOf
-- name    : UpperTheory.V.Ws.Eb.tanOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T14:21:02.505896+00:00
-- url     : https://prove2.me/theorems/0b5d422f-38e7-5b5a-8a08-3e639d18309d
-- title:
--   Eb: tan Of
-- statement:
--   The Eb construction uses the tan Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/EigenbasisLifts/EbSMul.lean#L16-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/EigenbasisLifts/EbSMul.lean#L16-L49

import Definitions.hex_0f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_IsTanZero
import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_e8.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_EbSMul
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial Matrix UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws UpperTheory.V.Ws.Eb GlobalTheory.GalOfCusp

theorem UpperTheory.V.Ws.Eb.tanOf :
    ∀ {K G : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {n : ℕ} (ρ' : G →* GL (Fin n) (DualNumber K)), Continuous ρ' →
        Continuous (W.pushRep (dF K) ρ') ∧ ∃ y ∈ Z1 (Loc.adGL (W.pushRep (dF K) ρ')), IsTan (W.pushRep (dF K) ρ') y ρ' := by sorry
