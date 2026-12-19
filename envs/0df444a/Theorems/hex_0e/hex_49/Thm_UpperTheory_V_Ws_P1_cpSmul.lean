-- Prove2me | Theorems.hex_0e.hex_49.Thm_UpperTheory_V_Ws_P1_cpSmul
-- name    : UpperTheory.V.Ws.P1.cpSmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T14:33:59.770753+00:00
-- url     : https://prove2.me/theorems/0e49ff19-4cc1-5f4d-80d8-35e8339c7ef7
-- title:
--   P1: cp Smul
-- statement:
--   The P1 construction uses the cp Smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ProjectiveLineFlags/CpSmul.lean#L33-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ProjectiveLineFlags/CpSmul.lean#L33-L53

import Definitions.hex_b7.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_PsPair
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Definitions.hex_a4.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_CpSmul
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp

theorem UpperTheory.V.Ws.P1.cpSmul :
    ∀ {n : ℕ} {R : Type} [CommRing R] (a : R) (M : Matrix (Fin n) (Fin n) R), (a • M).charpoly = M.charpoly.scaleRoots a ∧
          ∀ x : Fin n → R, (∏ i, (X - C (x i))).scaleRoots a = ∏ i, (X - C (a * x i)) := by sorry
