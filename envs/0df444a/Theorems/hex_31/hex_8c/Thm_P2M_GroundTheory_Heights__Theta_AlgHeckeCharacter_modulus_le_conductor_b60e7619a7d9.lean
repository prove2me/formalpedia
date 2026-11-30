-- Prove2me | Theorems.hex_31.hex_8c.Thm_P2M_GroundTheory_Heights__Theta_AlgHeckeCharacter_modulus_le_conductor_b60e7619a7d9
-- name    : P2M_GroundTheory_Heights__Theta_AlgHeckeCharacter_modulus_le_conductor_b60e7619a7d9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:58:23.470876+00:00
-- url     : https://prove2.me/theorems/318cf472-a4a3-5b32-aa91-2a98f5478e63
-- title:
--   P2 M Ground Theory Heights  Theta Alg Hecke Character modulus le conductor b60e7619a7d9: P2 M Ground Theory Heights  Theta Alg Hecke Character modulus le conductor b60e7619a7d9
-- statement:
--   The P2 M Ground Theory Heights  Theta Alg Hecke Character modulus le conductor b60e7619a7d9 construction uses the P2 M Ground Theory Heights  Theta Alg Hecke Character modulus le conductor b60e7619a7d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AlgebraicHecke/Characters.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/AlgebraicHecke/Characters.lean#L69-L70

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_df.hex_67.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements
import Definitions.hex_e4.hex_27.Def_GroundTheory_HeightsAndTheta_Theta_AlgebraicHecke_Characters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open NumberField NumberField.InfinitePlace IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  ComplexConjugate WithZero
open GroundTheory.Global
open scoped nonZeroDivisors
variable (E : Type*) [Field E] [NumberField E]
variable (LL : Type*) [Field LL] (ι : LL →+* ℂ)
open GroundTheory.Heights₂.Theta.AlgHeckeCharacter
variable {E LL ι} (ch : AlgHeckeCharacter E LL ι)

theorem P2M_GroundTheory_Heights__Theta_AlgHeckeCharacter_modulus_le_conductor_b60e7619a7d9 : ch.modulus ≤ ch.conductor := by sorry

alias «GroundTheory».«Heights₂».«Theta».«AlgHeckeCharacter».«modulus_le_conductor» := P2M_GroundTheory_Heights__Theta_AlgHeckeCharacter_modulus_le_conductor_b60e7619a7d9
