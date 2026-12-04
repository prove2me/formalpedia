-- Prove2me | Theorems.hex_01.hex_27.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_conj_unipGL
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.coe_conj_unipGL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:55:33.043677+00:00
-- url     : https://prove2.me/theorems/0127ed37-7b67-5b1c-a693-759c1a474be3
-- title:
--   Cuspidal Spectrum: coe conj unip GL
-- statement:
--   The Cuspidal Spectrum construction uses the coe conj unip GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsNormRconvLeSiegel.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsNormRconvLeSiegel.lean#L44-L49

import Mathlib
import Definitions.hex_ba.hex_e5.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_RconvDiff
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n

theorem GroundTheory.Automorphic.CuspidalSpectrum.coe_conj_unipGL {r : ℕ} (x : AdelicGLn.AdelicGL K n) (P : UPos n r → 𝔸[K]) :
    ((x⁻¹ * unipGL P * x : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) =
      1 + ((x⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * blockEntry P *
        (x : Matrix (Fin n) (Fin n) 𝔸[K]) := by sorry
