-- Prove2me | Theorems.hex_05.hex_3b.Thm_GlobalTheory_HSAmp_CoefTorus_geom_root
-- name    : GlobalTheory.HSAmp.CoefTorus.geom_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:55:08.125591+00:00
-- url     : https://prove2.me/theorems/053b40b3-9129-5b24-90ee-b8832406c6cb
-- title:
--   Coef Torus: geom root
-- statement:
--   The Coef Torus construction uses the geom root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsCoeffLeOfHomogeneousTorusBound.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsCoeffLeOfHomogeneousTorusBound.lean#L19-L31

import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsCoeffLeOfHomogeneousTorusBound
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.CoefTorus

theorem GlobalTheory.HSAmp.CoefTorus.geom_root {N m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (h0 : 0 < m) (h2 : m < 2 * N) :
    ∑ j : Fin N, (ζ ^ m) ^ (j : ℕ) = if m = N then (N : ℂ) else 0 := by sorry
