-- Prove2me | Theorems.hex_25.hex_5f.Thm_UpperTheory_V_Ws_phiAdj
-- name    : UpperTheory.V.Ws.phiAdj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:30:52.815224+00:00
-- url     : https://prove2.me/theorems/255f1195-3f4b-5a46-96fe-e32d216f6a5e
-- title:
--   Ws: phi Adj
-- statement:
--   The Ws construction uses the phi Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PhiCharacterResidues/AdjEqConj.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PhiCharacterResidues/AdjEqConj.lean#L17-L26

import Definitions.hex_8d.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PhiCharacterResidues_ContinuousResLe
import Definitions.hex_c6.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PhiCharacterResidues_AdjEqConj
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp

theorem UpperTheory.V.Ws.phiAdj :
    ∀ {R : Type} [CommRing R] (ν : R) (M N : M4 R), IsGSp ν M → M * N = 1 → (ν • N).charpoly = M.charpoly := by sorry
